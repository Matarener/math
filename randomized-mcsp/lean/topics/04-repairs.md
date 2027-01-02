# 04 · Repairs and the affine system

[Catalogue](README.md) · [Guide](../README.md) · [Start in Pruning](../MCSPAudit/Pruning.lean)

11 modules · 83 theorems · Draft 5-6

Bound marks, comparisons and first nonlinear encounters on the live program.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[Collect](#collect) · [Comparisons](#comparisons) · [Conditional](#conditional) · [Consequence](#consequence) · [Fanout](#fanout) · [FirstAND](#firstand) · [Formal](#formal) · [Ledger](#ledger) · [Pruning](#pruning) · [RepairTests](#repairtests) · [Three](#three)

## Collect

[Module](../MCSPAudit/Collect.lean) · 11 named theorems

### 0350 · [Audit.Repair.support_of_width](../MCSPAudit/Collect.lean#L14)

```lean
∀ (Ω : List Audit.Bits) (ts : Audit.Cut.Grove) (B : Nat),
  Audit.Cut.Bounded B ts → Audit.Repair.Projections Ω ts B → Audit.Repair.Supported Ω ts
```

### 0351 · [Audit.Repair.realizes_of_width](../MCSPAudit/Collect.lean#L22)

```lean
∀ (Ω : List Audit.Bits) (ts : Audit.Cut.Grove) (B : Nat),
  Audit.Repair.Projections Ω ts B → Audit.Cut.Realizes Ω ts B
```

### 0352 · [Audit.Repair.pair_support](../MCSPAudit/Collect.lean#L30)

```lean
∀ (Ω : List Audit.Bits) (ts : Audit.Cut.Grove),
  Audit.Repair.Supported Ω ts →
    ∀ (z : Audit.Guards.Pair),
      z ∈ Audit.Repair.firsts ts → Audit.Guards.Independent Ω [z.fst, z.snd]
```

### 0353 · [Audit.Repair.all_fails](../MCSPAudit/Collect.lean#L41)

```lean
∀ (Ω : List Audit.Bits) (ts : Audit.Cut.Grove),
  Audit.Guards.Uniform Ω →
    Audit.Repair.Supported Ω ts →
      Ω.length * Audit.Repair.originals ts ≤ 2 * Audit.total Ω (Audit.Repair.failures ts)
```

### 0354 · [Audit.Repair.all_paid](../MCSPAudit/Collect.lean#L55)

```lean
∀ (x : Audit.Bits) (ts : Audit.Cut.Grove),
  Audit.Cut.Sat x x x ts →
    Audit.Repair.failures ts x ≤
      (Audit.Repair.inputs x).sum x x x x ts + (Audit.Repair.roots x).sum x x x x ts
```

### 0355 · [Audit.Repair.add_cmp](../MCSPAudit/Collect.lean#L67)

```lean
∀ (x : Audit.Bits) (t : Audit.Cut.Piece) (ts : Audit.Cut.Grove),
  Audit.Forest.comparisons (Audit.Cut.prune x (Audit.Cut.forest x (t :: ts))) =
    Audit.Repair.singleCmp x t +
      Audit.Forest.comparisons (Audit.Cut.prune x (Audit.Cut.forest x ts))
```

### 0356 · [Audit.Repair.all_cmp](../MCSPAudit/Collect.lean#L72)

```lean
∀ (x : Audit.Bits) (ts : Audit.Cut.Grove),
  Audit.Cut.Sat x x x ts →
    Audit.Forest.comparisons (Audit.Cut.prune x (Audit.Cut.forest x ts)) ≤
      Audit.Repair.excepts.sum x x x x ts + Audit.Repair.originals ts
```

### 0357 · [Audit.Repair.prune_marks](../MCSPAudit/Collect.lean#L83)

```lean
∀ (x : Audit.Bits) (f : Audit.Forest), Audit.Forest.marks (Audit.Cut.prune x f) = f.marks
```

### 0358 · [Audit.Repair.emit_marks](../MCSPAudit/Collect.lean#L94)

```lean
∀ (x : Audit.Bits) (t : Audit.Cut.Piece),
  (Audit.Cut.emit x t).marks = Audit.Repair.mass (Audit.Repair.actual x t.fst)
```

### 0359 · [Audit.Repair.all_marks](../MCSPAudit/Collect.lean#L98)

```lean
∀ (x : Audit.Bits) (ts : Audit.Cut.Grove),
  (Audit.Cut.forest x ts).marks ≤
    Audit.Repair.pins.sum x x x x ts + (Audit.Repair.firsts ts).length +
      (Audit.Repair.inputs x).sum x x x x ts
```

### 0360 · [Audit.Repair.spoil_all](../MCSPAudit/Collect.lean#L112)

```lean
∀ (ts : Audit.Cut.Grove) (x y : Audit.Bits),
  Audit.Guards.tests (Audit.Repair.firsts ts) x y ≤
    Audit.Repair.losses.sum x y x y ts + (Audit.Repair.inputs x).sum x x x x ts +
      (Audit.Repair.inputs y).sum y y y y ts
```

## Comparisons

[Module](../MCSPAudit/Comparisons.lean) · 4 named theorems

### 0361 · [Audit.Repair.half_fail](../MCSPAudit/Comparisons.lean#L27)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (s : Audit.Side) (w : Audit.Program.Wire),
      (∃ y, y ∈ Ω ∧ Audit.Repair.differs s w y = true) →
        Ω.length ≤ 2 * Audit.total Ω fun x => (Audit.Repair.differs s w x).toNat
```

### 0362 · [Audit.Repair.fails_often](../MCSPAudit/Comparisons.lean#L58)

```lean
∀ (Ω : List Audit.Bits),
  Audit.Guards.Uniform Ω →
    ∀ (p : Audit.Cut.Piece),
      Audit.Repair.Full Ω (Audit.Repair.addresses p) →
        Ω.length * Audit.Repair.orig p ≤ 2 * Audit.total Ω (Audit.Repair.failAt p)
```

### 0363 · [Audit.Repair.fails_paid](../MCSPAudit/Comparisons.lean#L88)

```lean
∀ (p : Audit.Cut.Piece) (x : Audit.Bits),
  Audit.Cut.Raw.eval x x x p.fst = p.snd.val x x →
    Audit.Repair.failAt p x ≤ Audit.Repair.bad x p.fst + Audit.Repair.err x p.snd
```

### 0364 · [Audit.Repair.cmp_paid](../MCSPAudit/Comparisons.lean#L113)

```lean
∀ (p : Audit.Cut.Piece) (x : Audit.Bits),
  Audit.Cut.Raw.eval x x x p.fst = p.snd.val x x →
    Audit.Repair.singleCmp x p ≤ Audit.Repair.pin p.snd + Audit.Repair.orig p
```

## Conditional

[Module](../MCSPAudit/Conditional.lean) · 9 named theorems

### 0365 · [Audit.Repair.total_le](../MCSPAudit/Conditional.lean#L9)

```lean
∀ (Ω : List Audit.Bits) (a b : Audit.Bits → Nat),
  (∀ (x : Audit.Bits), a x ≤ b x) → Audit.total Ω a ≤ Audit.total Ω b
```

### 0366 · [Audit.Repair.pairs_le](../MCSPAudit/Conditional.lean#L15)

```lean
∀ (Ω : List Audit.Bits) (a b : Audit.Bits → Audit.Bits → Nat),
  (∀ (x y : Audit.Bits), a x y ≤ b x y) → Audit.Guards.pairSum Ω a ≤ Audit.Guards.pairSum Ω b
```

### 0367 · [Audit.Repair.exchange_sum](../MCSPAudit/Conditional.lean#L19)

```lean
∀ (xs ys : List Audit.Bits) (f : Audit.Bits → Audit.Bits → Nat),
  (Audit.total xs fun x => Audit.total ys (f x)) =
    Audit.total ys fun y => Audit.total xs fun x => f x y
```

### 0368 · [Audit.Repair.swap_sum](../MCSPAudit/Conditional.lean#L30)

```lean
∀ (Ω : List Audit.Bits) (f : Audit.Bits → Audit.Bits → Nat),
  (Audit.Guards.pairSum Ω fun x y => f y x) = Audit.Guards.pairSum Ω f
```

### 0369 · [Audit.Repair.symmetry](../MCSPAudit/Conditional.lean#L33)

```lean
∀ (z : Audit.Guards.Pair) (x y : Audit.Bits),
  (Audit.Guards.loss z x y).toNat = (Audit.Guards.loss z y x).toNat
```

### 0370 · [Audit.Repair.conditional](../MCSPAudit/Conditional.lean#L38)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (z : Audit.Guards.Pair),
      Audit.Guards.Independent Ω [z.fst, z.snd] →
        ∀ (x : Audit.Bits), 2 * List.countP (Audit.Guards.loss z x) Ω ≤ Ω.length
```

### 0371 · [Audit.Repair.charge_cap](../MCSPAudit/Conditional.lean#L72)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (z : Audit.Guards.Pair),
      Audit.Guards.Independent Ω [z.fst, z.snd] →
        ∀ (d : Audit.Bits → Nat),
          2 * Audit.Guards.pairSum Ω (Audit.Repair.charge z d) ≤ Ω.length * Audit.total Ω d
```

### 0372 · [Audit.Repair.one_pair_bound](../MCSPAudit/Conditional.lean#L92)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (t : Audit.Cut.Raw) (z : Audit.Guards.Pair),
      Audit.Repair.pairs t = [z] →
        Audit.Guards.Independent Ω [z.fst, z.snd] →
          Audit.Guards.pairSum Ω (Audit.Guards.tests (Audit.Repair.pairs t)) ≤
            Audit.Guards.pairSum Ω (Audit.Repair.actualL t) +
              Ω.length * Audit.total Ω (Audit.Repair.debt t)
```

### 0373 · [Audit.Repair.tree_average](../MCSPAudit/Conditional.lean#L108)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (t : Audit.Cut.Raw),
      (∀ (z : Audit.Guards.Pair),
          z ∈ Audit.Repair.pairs t → Audit.Guards.Independent Ω [z.fst, z.snd]) →
        Audit.Guards.pairSum Ω (Audit.Guards.tests (Audit.Repair.pairs t)) ≤
          Audit.Guards.pairSum Ω (Audit.Repair.actualL t) +
            Ω.length * Audit.total Ω (Audit.Repair.debt t)
```

## Consequence

[Module](../MCSPAudit/Consequence.lean) · 3 named theorems

### 0374 · [Audit.Repair.add_up](../MCSPAudit/Consequence.lean#L7)

```lean
∀ (xs : List Audit.Bits) (N a S p b : Nat) (c m e : Audit.Bits → Nat),
  (∀ (x : Audit.Bits), x ∈ xs → 2 * N + a ≤ S + 2 * (p + b) + 3 * c x + 22 * m x + 2 * e x) →
    2 * (xs.length * N) + xs.length * a ≤
      xs.length * S + 2 * (xs.length * p + xs.length * b) + 3 * Audit.total xs c +
          22 * Audit.total xs m +
        2 * Audit.total xs e
```

### 0375 · [Audit.Repair.sectionSix](../MCSPAudit/Consequence.lean#L21)

```lean
∀ (Ω A : List Audit.Bits) (ids : List Nat) (o : Audit.Program.Wire)
  (prog : List Audit.Program.Op) (w : Audit.Repair.Guesses) (B N p b τ : Nat),
  Audit.Repair.Live o prog →
    0 < B →
      0 < Ω.length →
        Audit.Guards.Uniform Ω →
          Audit.Repair.Projections Ω (Audit.Cut.prepared o prog (Audit.Repair.advice w) B) B →
            2 * Audit.Guards.pairSum Ω (Audit.Repair.L prog) ≤ Ω.length * (Ω.length * τ) →
              Ω ⊆ A →
                (Audit.Local A ids fun x => Audit.Program.run o prog x = true) →
                  A.length ≤ 2 ^ b →
                    ids.Nodup →
                      N ≤ ids.length + p →
                        (∀ (x : Audit.Bits), x ∈ Ω → Audit.Program.run o prog x = true) →
                          7 * (Ω.length * Audit.Program.ands prog) + 16 * (Ω.length * N) ≤
                            8 *
                              (Ω.length * prog.length + 2 * (Ω.length * p + Ω.length * b) +
                                      3 * Ω.length +
                                    25 * (Ω.length * Audit.Repair.H o prog w B) +
                                  44 * (Ω.length * τ) +
                                238 * Audit.total Ω (Audit.Repair.U o prog w))
```

### 0376 · [Audit.Repair.reduction](../MCSPAudit/Consequence.lean#L46)

```lean
∀ (Ω A : List Audit.Bits) (ids : List Nat) (o : Audit.Program.Wire)
  (prog : List Audit.Program.Op) (w : Audit.Repair.Guesses) (B N p b τ : Nat),
  Audit.Repair.Live o prog →
    0 < B →
      0 < Ω.length →
        Audit.Guards.Uniform Ω →
          Audit.Repair.Projections Ω (Audit.Cut.prepared o prog (Audit.Repair.advice w) B) B →
            2 * Audit.Guards.pairSum Ω (Audit.Repair.L prog) ≤ Ω.length * (Ω.length * τ) →
              Ω ⊆ A →
                (Audit.Local A ids fun x => Audit.Program.run o prog x = true) →
                  A.length ≤ 2 ^ b →
                    ids.Nodup →
                      N ≤ ids.length + p →
                        (∀ (x : Audit.Bits), x ∈ Ω → Audit.Program.run o prog x = true) →
                          ∀ (short : Audit.Bits → Prop) (d : Audit.Bits) (G : Nat),
                            (∀ (v : Audit.Bits),
                                short v →
                                  ∃ x,
                                    Audit.Program.run o prog (Audit.Program.add x v) ≠
                                      Audit.Program.run o prog x) →
                              ((∀ (v : Audit.Bits),
                                    short v → ¬Audit.Program.Kernel o prog v) →
                                  8 * (Ω.length * N) + G ≤
                                    4 * (Ω.length * Audit.Program.xors prog) +
                                      9 *
                                        (Ω.length * (Audit.Program.ports o prog d).length)) →
                                280 * (Ω.length * N) + 7 * G ≤
                                  140 * (Ω.length * prog.length) +
                                      112 *
                                        (2 * (Ω.length * p + Ω.length * b) + 3 * Ω.length +
                                              25 * (Ω.length * Audit.Repair.H o prog w B) +
                                            44 * (Ω.length * τ) +
                                          238 * Audit.total Ω (Audit.Repair.U o prog w)) +
                                    63 * Ω.length
```

## Fanout

[Module](../MCSPAudit/Fanout.lean) · 9 named theorems

### 0377 · [Audit.Repair.refs_fill](../MCSPAudit/Fanout.lean#L20)

```lean
∀ (t v : Audit.Cut.Raw) (j d : Nat),
  Audit.Cut.Raw.refs j (Audit.Cut.Raw.fill d v t) =
    Audit.Cut.Raw.refs d t * Audit.Cut.Raw.refs j v +
      if d = j then 0 else Audit.Cut.Raw.refs j t
```

### 0378 · [Audit.Repair.uses_plug](../MCSPAudit/Fanout.lean#L33)

```lean
∀ (ts : Audit.Cut.Grove) (v : Audit.Cut.Raw) (j d : Nat),
  Audit.Cut.uses j (Audit.Cut.plug d v ts) =
    Audit.Cut.uses d ts * Audit.Cut.Raw.refs j v + if d = j then 0 else Audit.Cut.uses j ts
```

### 0379 · [Audit.Repair.uses_insert](../MCSPAudit/Fanout.lean#L41)

```lean
∀ (i j : Nat) (g : Audit.Program.Op) (b : Audit.Cut.Link) (ts : Audit.Cut.Grove),
  Audit.Cut.uses j (Audit.Cut.insert i g b ts) =
    Audit.Repair.pinCount g j + if g.dst = j then 0 else Audit.Cut.uses j ts
```

### 0380 · [Audit.Repair.uses_build](../MCSPAudit/Fanout.lean#L51)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) (j i : Nat)
  (s : Audit.Cut.Env),
  Audit.Cut.uses j (Audit.Cut.build o adv p i s) = Audit.Repair.consumers o j p
```

### 0381 · [Audit.Repair.link_true](../MCSPAudit/Fanout.lean#L66)

```lean
∀ (w : Audit.Repair.Guesses) (i : Nat) (g : Audit.Program.Op) (s : Audit.Cut.Env),
  Audit.Repair.link w i g s =
    { truth := fun z => Audit.Cut.Raw.eval z z (s z) (Audit.Cut.single i g),
      guess := some (w i) }
```

### 0382 · [Audit.Repair.eval_sub](../MCSPAudit/Fanout.lean#L109)

```lean
∀ (z a : Audit.Bits) (j : Nat) (v t : Audit.Cut.Raw),
  Audit.Cut.Raw.eval z z a (Audit.Cut.Raw.fill j v t) =
    Audit.Cut.Raw.eval z z (Audit.Program.write a j (Audit.Cut.Raw.eval z z a v)) t
```

### 0383 · [Audit.Repair.tree_fill](../MCSPAudit/Fanout.lean#L113)

```lean
∀ (m : Audit.Repair.Meter) (x y a b : Audit.Bits) (j : Nat) (v t : Audit.Cut.Raw),
  m.tree x y a b (Audit.Cut.Raw.fill j v t) =
    m.tree x y (Audit.Program.write a j (Audit.Cut.Raw.eval x x a v))
        (Audit.Program.write b j (Audit.Cut.Raw.eval y y b v)) t +
      Audit.Cut.Raw.refs j t * m.tree x y a b v
```

### 0384 · [Audit.Repair.sum_plug](../MCSPAudit/Fanout.lean#L123)

```lean
∀ (m : Audit.Repair.Meter) (x y a b : Audit.Bits) (j : Nat) (v : Audit.Cut.Raw)
  (ts : Audit.Cut.Grove),
  m.sum x y a b (Audit.Cut.plug j v ts) =
    m.sum x y (Audit.Program.write a j (Audit.Cut.Raw.eval x x a v))
        (Audit.Program.write b j (Audit.Cut.Raw.eval y y b v)) ts +
      Audit.Cut.uses j ts * m.tree x y a b v
```

### 0385 · [Audit.Repair.sum_insert](../MCSPAudit/Fanout.lean#L136)

```lean
∀ (m : Audit.Repair.Meter) (x y : Audit.Bits) (s : Audit.Cut.Env) (i : Nat)
  (g : Audit.Program.Op) (w : Audit.Repair.Guesses) (ts : Audit.Cut.Grove),
  m.sum x y (s x) (s y) (Audit.Cut.insert i g (Audit.Repair.link w i g s) ts) =
    m.sum x y (Audit.Program.step g (s x)) (Audit.Program.step g (s y)) ts +
        Audit.Repair.gateFee m g (s x) (s y) +
      if Audit.Cut.uses g.dst ts = 1 then 0
      else
        Audit.Cut.uses g.dst ts * m.leaf (Audit.Repair.link w i g s) +
          m.target (Audit.Repair.link w i g s)
```

## FirstAND

[Module](../MCSPAudit/FirstAND.lean) · 10 named theorems

### 0386 · [Audit.Repair.full_left](../MCSPAudit/FirstAND.lean#L9)

```lean
∀ {Ω : List Audit.Bits} {a b : List Nat},
  Audit.Repair.Full Ω (a ++ b) → Audit.Repair.Full Ω a ∧ Audit.Repair.Full Ω b
```

### 0387 · [Audit.Repair.formal_local](../MCSPAudit/FirstAND.lean#L15)

```lean
∀ (x y : Audit.Bits) (t : Audit.Cut.Raw),
  Audit.Cut.EqOn x y (Audit.Cut.coords t) →
    Audit.Cut.View.eval x (Audit.Repair.formal t) =
      Audit.Cut.View.eval y (Audit.Repair.formal t)
```

### 0388 · [Audit.Repair.genuine](../MCSPAudit/FirstAND.lean#L34)

```lean
∀ (k : Bool) (s t : Audit.Side),
  Audit.Repair.mass (Audit.Cut.flatPair k s t).fst ≠ 0 → k = true ∧ Audit.Repair.Genuine s t
```

### 0389 · [Audit.Repair.hit_info](../MCSPAudit/FirstAND.lean#L50)

```lean
∀ (g : Audit.Program.Op) (a b : Audit.Cut.View) (z : Audit.Guards.Pair),
  z ∈ Audit.Repair.here g a b →
    ∃ l r,
      a = Audit.Cut.View.flat l ∧
        b = Audit.Cut.View.flat r ∧
          z = (Audit.Cut.signed l g.left.sign, Audit.Cut.signed r g.right.sign) ∧
            g.isAnd = true ∧ Audit.Repair.Genuine z.fst z.snd
```

### 0390 · [Audit.Repair.indep](../MCSPAudit/FirstAND.lean#L68)

```lean
∀ {Ω : List Audit.Bits} {s t : Audit.Side},
  Audit.Repair.Genuine s t →
    (∀ (x : Audit.Bits), ∃ y, y ∈ Ω ∧ s.eval x = s.eval y ∧ t.eval x = t.eval y) →
      Audit.Guards.Independent Ω [s, t]
```

### 0391 · [Audit.Repair.pairs_independent](../MCSPAudit/FirstAND.lean#L89)

```lean
∀ (Ω : List Audit.Bits) (t : Audit.Cut.Raw),
  Audit.Repair.Full Ω (Audit.Cut.coords t) →
    ∀ (z : Audit.Guards.Pair),
      z ∈ Audit.Repair.pairs t → Audit.Guards.Independent Ω [z.fst, z.snd]
```

### 0392 · [Audit.Repair.clean](../MCSPAudit/FirstAND.lean#L112)

```lean
∀ (x : Audit.Bits) (t : Audit.Cut.Raw) (s : Audit.Side),
  Audit.Repair.formal t = Audit.Cut.View.flat s →
    Audit.Repair.bad x t = 0 → s.eval x = Audit.Cut.Raw.eval x x x t
```

### 0393 · [Audit.Repair.and_loss](../MCSPAudit/FirstAND.lean#L120)

```lean
∀ (g : Audit.Program.Op),
  g.isAnd = true →
    ∀ (a b c d : Bool),
      ((a ^^ g.left.sign ^^ (c ^^ g.left.sign) ^^
              (b ^^ g.right.sign ^^ (d ^^ g.right.sign))) &&
            ((a ^^ g.left.sign) && (b ^^ g.right.sign)) ==
              ((c ^^ g.left.sign) && (d ^^ g.right.sign))).toNat =
        Audit.Repair.lost g a b c d
```

### 0394 · [Audit.Repair.test_append](../MCSPAudit/FirstAND.lean#L129)

```lean
∀ (a b : List Audit.Guards.Pair) (x y : Audit.Bits),
  Audit.Guards.tests (a ++ b) x y = Audit.Guards.tests a x y + Audit.Guards.tests b x y
```

### 0395 · [Audit.Repair.spoil_tree](../MCSPAudit/FirstAND.lean#L133)

```lean
∀ (t : Audit.Cut.Raw) (x y : Audit.Bits),
  Audit.Guards.tests (Audit.Repair.pairs t) x y ≤
    Audit.Repair.losses.tree x y x y t + Audit.Repair.bad x t + Audit.Repair.bad y t
```

## Formal

[Module](../MCSPAudit/Formal.lean) · 11 named theorems

### 0396 · [Audit.Repair.grow_mass](../MCSPAudit/Formal.lean#L10)

```lean
∀ (z : Audit.Step) (m : Audit.Marked), (Audit.Cut.grow z m).marks = m.marks
```

### 0397 · [Audit.Repair.flip_mass](../MCSPAudit/Formal.lean#L13)

```lean
∀ (v : Audit.Cut.View) (k : Bool),
  Audit.Repair.mass (Audit.Cut.View.flip k v) = Audit.Repair.mass v
```

### 0398 · [Audit.Repair.join_val](../MCSPAudit/Formal.lean#L39)

```lean
∀ (g : Audit.Program.Op) (l r : Audit.Cut.View) (y : Audit.Bits),
  Audit.Cut.View.eval y (Audit.Repair.joinV g l r) =
    Audit.Cut.applyGate g (Audit.Cut.View.eval y l) (Audit.Cut.View.eval y r)
```

### 0399 · [Audit.Repair.flat_mass](../MCSPAudit/Formal.lean#L44)

```lean
∀ (k : Bool) (l r : Audit.Side), Audit.Repair.mass (Audit.Cut.flatPair k l r).fst ≤ 1
```

### 0400 · [Audit.Repair.join_mass](../MCSPAudit/Formal.lean#L56)

```lean
∀ (g : Audit.Program.Op) (l r : Audit.Cut.View),
  Audit.Repair.mass (Audit.Repair.joinV g l r) =
    Audit.Repair.mass l + Audit.Repair.mass r + (Audit.Repair.here g l r).length
```

### 0401 · [Audit.Repair.original_count](../MCSPAudit/Formal.lean#L71)

```lean
∀ (x : Audit.Bits) (t : Audit.Cut.Raw),
  Audit.Repair.mass (Audit.Repair.formal t) =
    Audit.Repair.pins.tree x x x x t + (Audit.Repair.pairs t).length
```

### 0402 · [Audit.Repair.mark_pos](../MCSPAudit/Formal.lean#L82)

```lean
∀ (m : Audit.Marked), 0 < m.marks
```

### 0403 · [Audit.Repair.zero_flat](../MCSPAudit/Formal.lean#L85)

```lean
∀ (v : Audit.Cut.View), Audit.Repair.mass v = 0 → ∃ s, v = Audit.Cut.View.flat s
```

### 0404 · [Audit.Repair.bad_node](../MCSPAudit/Formal.lean#L91)

```lean
∀ (x : Audit.Bits) (i : Nat) (g : Audit.Program.Op) (l r : Audit.Cut.Raw),
  Audit.Repair.bad x (Audit.Cut.Raw.node i g l r) =
    Audit.Repair.bad x l + Audit.Repair.bad x r
```

### 0405 · [Audit.Repair.no_change](../MCSPAudit/Formal.lean#L94)

```lean
∀ (x : Audit.Bits) (t : Audit.Cut.Raw),
  (∀ (s : Audit.Side),
      Audit.Repair.actual x t = Audit.Cut.View.flat s →
        Audit.Repair.formal t = Audit.Cut.View.flat s ∧ Audit.Repair.bad x t = 0) ∧
    ∀ (s : Audit.Side),
      Audit.Repair.formal t = Audit.Cut.View.flat s →
        Audit.Repair.bad x t = 0 → Audit.Repair.actual x t = Audit.Cut.View.flat s
```

### 0406 · [Audit.Repair.mark_budget](../MCSPAudit/Formal.lean#L126)

```lean
∀ (x : Audit.Bits) (t : Audit.Cut.Raw),
  Audit.Repair.mass (Audit.Repair.actual x t) ≤
    Audit.Repair.mass (Audit.Repair.formal t) + Audit.Repair.bad x t
```

## Ledger

[Module](../MCSPAudit/Ledger.lean) · 7 named theorems

### 0407 · [Audit.Repair.count_step](../MCSPAudit/Ledger.lean#L15)

```lean
∀ (m : Audit.Repair.Meter) (o : Audit.Program.Wire) (p : List Audit.Program.Op)
  (g : Audit.Program.Op) (i : Nat) (s : Audit.Cut.Env) (w : Audit.Repair.Guesses)
  (x y : Audit.Bits),
  m.sum x y (s x) (s y) (Audit.Cut.build o (Audit.Repair.advice w) (g :: p) i s) =
    m.sum x y (Audit.Program.step g (s x)) (Audit.Program.step g (s y))
          (Audit.Cut.build o (Audit.Repair.advice w) p (i + 1) fun z =>
            Audit.Program.step g (s z)) +
        Audit.Repair.gateFee m g (s x) (s y) +
      if Audit.Repair.consumers o g.dst p = 1 then 0
      else
        Audit.Repair.consumers o g.dst p * m.leaf (Audit.Repair.link w i g s) +
          m.target (Audit.Repair.link w i g s)
```

### 0408 · [Audit.Repair.build_counts](../MCSPAudit/Ledger.lean#L28)

```lean
∀ (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (x y : Audit.Bits)
  (p : List Audit.Program.Op) (i : Nat) (s : Audit.Cut.Env),
  Audit.Repair.Live o p →
    have ts := Audit.Cut.build o (Audit.Repair.advice w) p i s;
    (Audit.Repair.inputs x).sum x x (s x) (s x) ts ≤ 2 * Audit.Repair.errors o w x p i s ∧
      (Audit.Repair.roots x).sum x x (s x) (s x) ts ≤ Audit.Repair.errors o w x p i s ∧
        Audit.Repair.pins.sum x x (s x) (s x) ts = 0 ∧
          Audit.Repair.excepts.sum x x (s x) (s x) ts = 1 ∧
            Audit.Repair.losses.sum x y (s x) (s y) ts = Audit.Repair.L p (s x) (s y)
```

### 0409 · [Audit.Repair.sum_app](../MCSPAudit/Ledger.lean#L56)

```lean
∀ (m : Audit.Repair.Meter) (x y a b : Audit.Bits) (ts us : Audit.Cut.Grove),
  m.sum x y a b (ts ++ us) = m.sum x y a b ts + m.sum x y a b us
```

### 0410 · [Audit.Repair.paid_detach](../MCSPAudit/Ledger.lean#L67)

```lean
∀ {m : Audit.Repair.Meter} {x y : Audit.Bits} {c : Nat},
  Audit.Repair.Fee m c →
    ∀ (B : Nat) {t : Audit.Cut.Raw} {a : Audit.Cut.Chunk},
      Audit.Repair.Paid m x y c t a → Audit.Repair.Paid m x y c t (Audit.Cut.detach B a)
```

### 0411 · [Audit.Repair.paid_chop](../MCSPAudit/Ledger.lean#L78)

```lean
∀ {m : Audit.Repair.Meter} (x y : Audit.Bits) {c : Nat},
  Audit.Repair.Fee m c →
    ∀ {B : Nat},
      0 < B → ∀ (t : Audit.Cut.Raw), Audit.Repair.Paid m x y c t (Audit.Cut.chop B t)
```

### 0412 · [Audit.Repair.paid_split](../MCSPAudit/Ledger.lean#L94)

```lean
∀ {m : Audit.Repair.Meter} (x y : Audit.Bits) {c : Nat},
  Audit.Repair.Fee m c →
    ∀ {B : Nat},
      0 < B →
        ∀ (ts : Audit.Cut.Grove),
          List.length ts ≤ (Audit.Cut.splitAll B ts).length ∧
            m.sum x y x y (Audit.Cut.splitAll B ts) =
              m.sum x y x y ts + ((Audit.Cut.splitAll B ts).length - List.length ts) * c
```

### 0413 · [Audit.Repair.accounts](../MCSPAudit/Ledger.lean#L111)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (w : Audit.Repair.Guesses),
  Audit.Repair.Live o p →
    ∀ {B : Nat},
      0 < B →
        ∀ (x y : Audit.Bits),
          have ts := Audit.Cut.prepared o p (Audit.Repair.advice w) B;
          (Audit.Repair.inputs x).sum x x x x ts ≤ 2 * Audit.Repair.U o p w x ∧
            (Audit.Repair.roots x).sum x x x x ts ≤ Audit.Repair.U o p w x ∧
              Audit.Repair.pins.sum x x x x ts = Audit.Repair.H o p w B ∧
                Audit.Repair.excepts.sum x x x x ts = Audit.Repair.H o p w B + 1 ∧
                  Audit.Repair.losses.sum x y x y ts = Audit.Repair.L p x y
```

## Pruning

[Module](../MCSPAudit/Pruning.lean) · 4 named theorems

### 0414 · [Audit.Repair.unused](../MCSPAudit/Pruning.lean#L13)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (j : Nat) (a b : Audit.Bits),
  Audit.Repair.consumers o j p = 0 →
    (∀ (i : Nat), i ≠ j → a i = b i) → Audit.Program.run o p a = Audit.Program.run o p b
```

### 0415 · [Audit.Repair.prune_live](../MCSPAudit/Pruning.lean#L40)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op),
  Audit.Repair.Live o (Audit.Repair.trim o p) ∧
    (Audit.Repair.trim o p).Sublist p ∧
      ∀ (x : Audit.Bits),
        Audit.Program.run o (Audit.Repair.trim o p) x = Audit.Program.run o p x
```

### 0416 · [Audit.Repair.preserves](../MCSPAudit/Pruning.lean#L56)

```lean
∀ (o : Audit.Program.Wire) (c : List Audit.Cut.Binary),
  Audit.Repair.Live o (Audit.Repair.core o c) ∧
    (Audit.Repair.core o c).length ≤ c.length ∧
      ∀ (x : Audit.Bits),
        Audit.Program.run o (Audit.Repair.core o c) x = Audit.Cut.original o c x
```

### 0417 · [Audit.Repair.source_three](../MCSPAudit/Pruning.lean#L65)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    0 < Ω.length →
      ∀ (o : Audit.Program.Wire) (c : List Audit.Cut.Binary) (w : Audit.Repair.Guesses)
        {B : Nat},
        0 < B →
          Audit.Repair.Projections Ω
              (Audit.Cut.prepared o (Audit.Repair.core o c) (Audit.Repair.advice w) B) B →
            ∀ (τ : Nat),
              2 * Audit.Guards.pairSum Ω (Audit.Repair.L (Audit.Repair.core o c)) ≤
                  Ω.length * (Ω.length * τ) →
                have q := Audit.Repair.core o c;
                (∀ (x : Audit.Bits), Audit.Program.run o q x = Audit.Cut.original o c x) ∧
                  B * Audit.Repair.H o q w B ≤ c.length ∧
                    (∀ (x : Audit.Bits),
                        Audit.Repair.M o q w B x ≤
                          Audit.Repair.H o q w B + Audit.Repair.J o q w B +
                            2 * Audit.Repair.U o q w x) ∧
                      Audit.total Ω (Audit.Repair.C o q w B) ≤
                          Ω.length * (Audit.Repair.H o q w B + 1) +
                            6 * Audit.total Ω (Audit.Repair.U o q w) ∧
                        Ω.length * Audit.Repair.J o q w B ≤
                          2 * (Ω.length * τ) + 8 * Audit.total Ω (Audit.Repair.U o q w)
```

## RepairTests

[Module](../MCSPAudit/RepairTests.lean) · 4 named theorems

### 0418 · [Audit.Repair.Checks.double_read](../MCSPAudit/RepairTests.lean#L13)

```lean
Audit.Repair.consumers Audit.Cut.Examples.outWire 2
      [Audit.Cut.Examples.gate 2 2 2 true, Audit.Cut.Examples.gate 4 2 1 false] =
    2 ∧
  Audit.Repair.U Audit.Cut.Examples.outWire Audit.Cut.Examples.overwrite
        Audit.Repair.Checks.wrong Audit.Repair.Checks.z =
      1 ∧
    (Audit.Repair.inputs Audit.Repair.Checks.z).sum Audit.Repair.Checks.z
          Audit.Repair.Checks.z Audit.Repair.Checks.z Audit.Repair.Checks.z
          (Audit.Cut.prepared Audit.Cut.Examples.outWire Audit.Cut.Examples.overwrite
            (Audit.Repair.advice Audit.Repair.Checks.wrong) 1) =
        2 ∧
      (Audit.Repair.roots Audit.Repair.Checks.z).sum Audit.Repair.Checks.z
          Audit.Repair.Checks.z Audit.Repair.Checks.z Audit.Repair.Checks.z
          (Audit.Cut.prepared Audit.Cut.Examples.outWire Audit.Cut.Examples.overwrite
            (Audit.Repair.advice Audit.Repair.Checks.wrong) 1) =
        1
```

### 0419 · [Audit.Repair.Checks.dead_root](../MCSPAudit/RepairTests.lean#L19)

```lean
Audit.Repair.U Audit.Cut.Examples.outWire Audit.Repair.Checks.dead Audit.Repair.Checks.wrong
      Audit.Repair.Checks.z =
    0 ∧
  (Audit.Repair.roots Audit.Repair.Checks.z).sum Audit.Repair.Checks.z Audit.Repair.Checks.z
        Audit.Repair.Checks.z Audit.Repair.Checks.z
        (Audit.Cut.prepared Audit.Cut.Examples.outWire Audit.Repair.Checks.dead
          (Audit.Repair.advice Audit.Repair.Checks.wrong) 1) =
      1 ∧
    (Audit.Repair.trim Audit.Cut.Examples.outWire Audit.Repair.Checks.dead).length = 0
```

### 0420 · [Audit.Repair.Checks.first_mark](../MCSPAudit/RepairTests.lean#L25)

```lean
Audit.Repair.J Audit.Cut.Examples.outWire Audit.Repair.Checks.singleAnd
    Audit.Repair.Checks.wrong 1 =
  1
```

### 0421 · [Audit.Repair.Checks.missing_projection](../MCSPAudit/RepairTests.lean#L58)

```lean
Audit.Guards.Uniform [Audit.Repair.Checks.z] ∧
  Audit.Repair.Live Audit.Cut.Examples.outWire Audit.Repair.Checks.singleAnd ∧
    Audit.Guards.pairSum [Audit.Repair.Checks.z]
          (Audit.Repair.L Audit.Repair.Checks.singleAnd) =
        0 ∧
      Audit.total [Audit.Repair.Checks.z]
            (Audit.Repair.U Audit.Cut.Examples.outWire Audit.Repair.Checks.singleAnd
              Audit.Repair.Checks.wrong) =
          0 ∧
        Audit.Repair.J Audit.Cut.Examples.outWire Audit.Repair.Checks.singleAnd
            Audit.Repair.Checks.wrong 1 =
          1
```

## Three

[Module](../MCSPAudit/Three.lean) · 11 named theorems

### 0422 · [Audit.Repair.grove_average](../MCSPAudit/Three.lean#L10)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (ts : Audit.Cut.Grove),
      (∀ (z : Audit.Guards.Pair),
          z ∈ Audit.Repair.firsts ts → Audit.Guards.Independent Ω [z.fst, z.snd]) →
        Audit.Guards.pairSum Ω (Audit.Guards.tests (Audit.Repair.firsts ts)) ≤
          Audit.Guards.pairSum Ω (Audit.Repair.measured ts) +
            Ω.length * Audit.total Ω (Audit.Repair.edits ts)
```

### 0423 · [Audit.Repair.sat_self](../MCSPAudit/Three.lean#L39)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (w : Audit.Repair.Guesses) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits), Audit.Cut.Sat x x x (Audit.Cut.prepared o p (Audit.Repair.advice w) B)
```

### 0424 · [Audit.Repair.marks](../MCSPAudit/Three.lean#L43)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (w : Audit.Repair.Guesses),
  Audit.Repair.Live o p →
    ∀ {B : Nat},
      0 < B →
        ∀ (x : Audit.Bits),
          Audit.Repair.M o p w B x ≤
            Audit.Repair.H o p w B + Audit.Repair.J o p w B + 2 * Audit.Repair.U o p w x
```

### 0425 · [Audit.Repair.pointwise_cmp](../MCSPAudit/Three.lean#L51)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (w : Audit.Repair.Guesses),
  Audit.Repair.Live o p →
    ∀ {B : Nat},
      0 < B →
        ∀ (x : Audit.Bits),
          Audit.Repair.C o p w B x ≤
            Audit.Repair.H o p w B + 1 +
              Audit.Repair.originals (Audit.Cut.prepared o p (Audit.Repair.advice w) B)
```

### 0426 · [Audit.Repair.failure_budget](../MCSPAudit/Three.lean#L58)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (w : Audit.Repair.Guesses),
  Audit.Repair.Live o p →
    ∀ {B : Nat},
      0 < B →
        ∀ (x : Audit.Bits),
          Audit.Repair.failures (Audit.Cut.prepared o p (Audit.Repair.advice w) B) x ≤
            3 * Audit.Repair.U o p w x
```

### 0427 · [Audit.Repair.comparisons](../MCSPAudit/Three.lean#L65)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (w : Audit.Repair.Guesses),
      Audit.Repair.Live o p →
        ∀ {B : Nat},
          0 < B →
            Audit.Repair.Supported Ω (Audit.Cut.prepared o p (Audit.Repair.advice w) B) →
              Audit.total Ω (Audit.Repair.C o p w B) ≤
                Ω.length * (Audit.Repair.H o p w B + 1) +
                  6 * Audit.total Ω (Audit.Repair.U o p w)
```

### 0428 · [Audit.Repair.spoil](../MCSPAudit/Three.lean#L79)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (w : Audit.Repair.Guesses),
  Audit.Repair.Live o p →
    ∀ {B : Nat},
      0 < B →
        ∀ (x y : Audit.Bits),
          Audit.Guards.tests
              (Audit.Repair.firsts (Audit.Cut.prepared o p (Audit.Repair.advice w) B)) x y ≤
            Audit.Repair.L p x y + 2 * Audit.Repair.U o p w x + 2 * Audit.Repair.U o p w y
```

### 0429 · [Audit.Repair.raw_hits](../MCSPAudit/Three.lean#L88)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (w : Audit.Repair.Guesses),
      Audit.Repair.Live o p →
        ∀ {B : Nat},
          0 < B →
            Audit.Repair.Supported Ω (Audit.Cut.prepared o p (Audit.Repair.advice w) B) →
              Ω.length * Ω.length * Audit.Repair.J o p w B ≤
                4 * Audit.Guards.pairSum Ω (Audit.Repair.L p) +
                  8 * (Ω.length * Audit.total Ω (Audit.Repair.U o p w))
```

### 0430 · [Audit.Repair.hits](../MCSPAudit/Three.lean#L109)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    0 < Ω.length →
      ∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (w : Audit.Repair.Guesses),
        Audit.Repair.Live o p →
          ∀ {B : Nat},
            0 < B →
              Audit.Repair.Supported Ω (Audit.Cut.prepared o p (Audit.Repair.advice w) B) →
                ∀ (τ : Nat),
                  2 * Audit.Guards.pairSum Ω (Audit.Repair.L p) ≤ Ω.length * (Ω.length * τ) →
                    Ω.length * Audit.Repair.J o p w B ≤
                      2 * (Ω.length * τ) + 8 * Audit.total Ω (Audit.Repair.U o p w)
```

### 0431 · [Audit.Repair.three](../MCSPAudit/Three.lean#L120)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    0 < Ω.length →
      ∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (w : Audit.Repair.Guesses),
        Audit.Repair.Live o p →
          ∀ {B : Nat},
            0 < B →
              Audit.Repair.Projections Ω (Audit.Cut.prepared o p (Audit.Repair.advice w) B)
                  B →
                ∀ (τ : Nat),
                  2 * Audit.Guards.pairSum Ω (Audit.Repair.L p) ≤ Ω.length * (Ω.length * τ) →
                    (∀ (x : Audit.Bits),
                        Audit.Repair.M o p w B x ≤
                          Audit.Repair.H o p w B + Audit.Repair.J o p w B +
                            2 * Audit.Repair.U o p w x) ∧
                      Audit.total Ω (Audit.Repair.C o p w B) ≤
                          Ω.length * (Audit.Repair.H o p w B + 1) +
                            6 * Audit.total Ω (Audit.Repair.U o p w) ∧
                        Ω.length * Audit.Repair.J o p w B ≤
                          2 * (Ω.length * τ) + 8 * Audit.total Ω (Audit.Repair.U o p w)
```

### 0432 · [Audit.Repair.repair_data](../MCSPAudit/Three.lean#L130)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (w : Audit.Repair.Guesses),
      Audit.Repair.Live o p →
        ∀ {B : Nat},
          0 < B →
            Audit.Repair.Supported Ω (Audit.Cut.prepared o p (Audit.Repair.advice w) B) →
              Audit.RepairData Ω (Audit.Cut.reduced o p (Audit.Repair.advice w) B)
                (Audit.Repair.U o p w) (Audit.Repair.H o p w B) (Audit.Repair.J o p w B)
                (Audit.Repair.originals (Audit.Cut.prepared o p (Audit.Repair.advice w) B))
```
