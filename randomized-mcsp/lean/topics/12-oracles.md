# 12 · Adaptive queries and total arity

[Catalogue](README.md) · [Guide](../README.md) · [Start in OMain](../MCSPAudit/OMain.lean)

24 modules · 96 theorems · Draft 11

Quantify how the sum of query widths reduces the additive gain.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[OAbove](#oabove) · [OAdvice](#oadvice) · [OBasic](#obasic) · [OBudget](#obudget) · [OCounter](#ocounter) · [OCutoff](#ocutoff) · [OForest](#oforest) · [OFreeze](#ofreeze) · [OGain](#ogain) · [OLedger](#oledger) · [OMain](#omain) · [OMargin](#omargin) · [OMeter](#ometer) · [ONand](#onand) · [OPair](#opair) · [OPhysical](#ophysical) · [OSix](#osix) · [OThree](#othree) · [OThreshold](#othreshold) · [OTie](#otie) · [OTransfer](#otransfer) · [OTrim](#otrim) · [OWires](#owires) · [OXor](#oxor)

## OAbove

[Module](../MCSPAudit/OAbove.lean) · 2 named theorems

### 0927 · [Audit.O11.slack_upper](../MCSPAudit/OAbove.lean#L11)

```lean
∀ {R b B j t h u S N P k z e : Nat},
  e + z = k →
    S ≤ 2 * N + t →
      B * j ≤ S →
        2 * N + t < B * (h + 1) →
          2 * (2 * N + t + k) * b < (u + 1) * (u + 1) →
            j ≤ h ∧
              Audit.Packing.slack (S + e) N (Audit.Packing.lossK (S + k) N P R b + e) ≤
                t + 1 + 2 * Audit.Packing.K N P R b u + 3 * (k - z)
```

### 0928 · [Audit.O11.above_two](../MCSPAudit/OAbove.lean#L29)

```lean
∀ {Ω A : List Audit.Bits} {ids P : Audit.Row} {js : List Audit.Spec.Test.Column} {D : Int}
  {o : Audit.Program.Wire} {p : Audit.O11.Prog} {R b B r F j t h u : Nat},
  Audit.O11.Good Ω A o p ids P R b →
    Audit.Spec.Test.Data Ω ids js D →
      ids ≠ [] →
        3 ≤ B →
          Audit.Spec.projects Ω ids (2 * B + 1) →
            2 ≤ R →
              (∀ (w : Audit.Repair.Guesses),
                  (∀ (i : Nat), (w i).src ∈ ids) →
                    List.flatMap Audit.Repair.addresses (Audit.O11.prepared11 o p w B) ⊆
                      ids) →
                (∀ (v : Audit.Bits),
                    Audit.X7.Short ids r v →
                      ∃ x,
                        Audit.O11.eval o p (Audit.Program.add x v) ≠ Audit.O11.eval o p x) →
                  2 ≤ r →
                    2 * j ≤ r →
                      List.length ids < F ^ j →
                        1 ≤ F →
                          Audit.O11.Limit (List.length ids) (List.length P) b R B r F t h u
                              (Audit.O11.arity p) (Audit.O11.queries p) D
                              (Audit.Spec.mass js) →
                            2 * List.length ids + t < Audit.O11.S p
```

## OAdvice

[Module](../MCSPAudit/OAdvice.lean) · 4 named theorems

### 0929 · [Audit.O11.charge_cons](../MCSPAudit/OAdvice.lean#L20)

```lean
∀ (Ω : List Audit.Bits) (ns : Audit.Spec.Noise) (o : Audit.Program.Wire) (g : Audit.O11.Inst)
  (p : Audit.O11.Prog) (s : Audit.Cut.Env),
  Audit.O11.charge Ω ns o (g :: p) s =
    (↑(Audit.O11.wt o g p) * Audit.Spec.cost Ω ns fun x => Audit.O11.val g (s x)) +
      Audit.O11.charge Ω ns o p fun x => Audit.O11.tick g (s x)
```

### 0930 · [Audit.O11.fixed_advice](../MCSPAudit/OAdvice.lean#L27)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {ns : Audit.Spec.Noise} {gap : Int},
  Audit.Spec.Spectrum Ω ids ns gap →
    Audit.Spec.Six Ω ids →
      ids.Nodup →
        0 < Audit.Spec.mass Ω →
          ids ≠ [] →
            ∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (s : Audit.Cut.Env) (i : Nat)
              (prev : Audit.Repair.Guesses),
              (∀ (j : Nat), (prev j).src ∈ ids) →
                ∃ w,
                  (∀ (j : Nat), (w j).src ∈ ids) ∧
                    (∀ (j : Nat), j < i → w j = prev j) ∧
                      2 * gap * ↑(Audit.total Ω fun x => Audit.O11.mistakesAt o w x p i s) ≤
                        13 *
                          (3 * Audit.Spec.mass Ω * Audit.Spec.mass ns * ↑(Audit.O11.W o p) -
                            4 * Audit.O11.charge Ω ns o p s)
```

### 0931 · [Audit.O11.coupled_lower](../MCSPAudit/OAdvice.lean#L59)

```lean
∀ {Ω A : List Audit.Bits} {ids P : List Nat} {ns : Audit.Spec.Noise} {gap : Int}
  {o : Audit.Program.Wire} {p : Audit.O11.Prog} {R b : Nat},
  Audit.O11.Good Ω A o p ids P R b →
    Audit.Spec.Spectrum Ω ids ns gap →
      Audit.Spec.Six Ω ids →
        ids ≠ [] →
          have k := Audit.O11.penalty p ids.length P.length R b;
          3 * Audit.Spec.mass Ω * Audit.Spec.mass ns * ↑(Audit.O11.W o p) -
              4 * Audit.O11.charge Ω ns o p id ≤
            Audit.Spec.mass Ω * Audit.Spec.mass ns *
              (3 * (↑(Audit.O11.S p) + ↑(Audit.O11.excess p) + 1 - 2 * Audit.Spec.mass ids) +
                4 * ↑k)
```

### 0932 · [Audit.O11.weighted_errors](../MCSPAudit/OAdvice.lean#L79)

```lean
∀ {Ω A : List Audit.Bits} {ids P : List Nat} {ns : Audit.Spec.Noise} {gap : Int}
  {o : Audit.Program.Wire} {p : Audit.O11.Prog} {R b : Nat},
  Audit.O11.Good Ω A o p ids P R b →
    Audit.Spec.Spectrum Ω ids ns gap →
      Audit.Spec.Six Ω ids →
        ids ≠ [] →
          have k := Audit.O11.penalty p ids.length P.length R b;
          have τ := Audit.Packing.slack (Audit.O11.S p + Audit.O11.excess p) ids.length k;
          ∃ w,
            (∀ (j : Nat), (w j).src ∈ ids) ∧
              2 * gap * ↑(Audit.total Ω (Audit.O11.U0 o p w)) ≤
                  13 * Audit.Spec.mass Ω * Audit.Spec.mass ns * (3 * ↑τ - 2 * ↑k) ∧
                2 * gap * ↑(Audit.total Ω (Audit.O11.U0 o p w)) ≤
                  39 * Audit.Spec.mass Ω * Audit.Spec.mass ns * ↑τ
```

## OBasic

[Module](../MCSPAudit/OBasic.lean) · 3 named theorems

### 0933 · [Audit.O11.split_cost](../MCSPAudit/OBasic.lean#L79)

```lean
∀ (p : Audit.O11.Prog),
  Audit.O11.X p + Audit.O11.A p = Audit.O11.S p ∧
    Audit.O11.excess p + Audit.O11.queries p = Audit.O11.arity p ∧
      Audit.O11.S p + Audit.O11.queries p = List.length p
```

### 0934 · [Audit.O11.fees](../MCSPAudit/OBasic.lean#L90)

```lean
∀ (g : Audit.O11.Inst) (p : Audit.O11.Prog),
  Audit.O11.excess (g :: p) = Audit.O11.toll g + Audit.O11.excess p ∧
    Audit.O11.S (g :: p) + Audit.O11.arity (g :: p) =
        Audit.O11.S p + Audit.O11.arity p + List.length g.args - 1 +
          (Audit.O11.queries (g :: p) - Audit.O11.queries p) ∧
      Audit.O11.S (g :: p) + Audit.O11.excess (g :: p) + 1 =
        Audit.O11.S p + Audit.O11.excess p + List.length g.args
```

### 0935 · [Audit.O11.same_val](../MCSPAudit/OBasic.lean#L98)

```lean
∀ (g : Audit.O11.Inst) (x y : Audit.Bits),
  (∀ (i : Nat), i ∈ g.args → x i = y i) → Audit.O11.val g x = Audit.O11.val g y
```

## OBudget

[Module](../MCSPAudit/OBudget.lean) · 2 named theorems

### 0936 · [Audit.O11.price](../MCSPAudit/OBudget.lean#L7)

```lean
∀ (r F k z u v : Nat) (D L : Int),
  Audit.O11.debit r F k z u v D L =
    (5 + 4 * ↑F) * (↑r + 1) *
      ((2521 * D + 297024 * L) * ↑k - (1312 * D + 297024 * L) * ↑z +
        64 * (44 * D + 6188 * L) * (↑u - ↑v))
```

### 0937 · [Audit.O11.budget](../MCSPAudit/OBudget.lean#L15)

```lean
∀ {N P b R B r F t h u k z m : Nat} {D L : Int},
  0 < D →
    D ≤ L →
      z ≤ k →
        k ≤ m →
          Audit.O11.Limit N P b R B r F t h u m 0 D L →
            Audit.O11.Limit N P b R B r F t h u k z D L
```

## OCounter

[Module](../MCSPAudit/OCounter.lean) · 6 named theorems

### 0938 · [Audit.O11.constants](../MCSPAudit/OCounter.lean#L10)

```lean
∀ {ids : Audit.Row},
  ids ≠ [] → (Audit.O11.Easy ids fun x => false) ∧ Audit.O11.Easy ids fun x => true
```

### 0939 · [Audit.O11.match_easy](../MCSPAudit/OCounter.lean#L15)

```lean
∀ {ids : Audit.Row},
  ids ≠ [] →
    ∀ (y : Audit.Bits) (l : Audit.Row),
      l ⊆ ids → Audit.O11.Easy ids (Audit.Sampling.matchOn l y)
```

### 0940 · [Audit.O11.dnf](../MCSPAudit/OCounter.lean#L27)

```lean
∀ {ids : Audit.Row},
  ids ≠ [] →
    ∀ (ys : List Audit.Bits),
      Audit.O11.Easy ids fun x => ys.any fun y => Audit.Sampling.matchOn ids y x
```

### 0941 · [Audit.O11.extent](../MCSPAudit/OCounter.lean#L33)

```lean
∀ (l : Audit.Row), ∃ b, ∀ (i : Nat), i ∈ l → i < b
```

### 0942 · [Audit.O11.match_iff](../MCSPAudit/OCounter.lean#L44)

```lean
∀ {ids : Audit.Row} {x y : Audit.Bits},
  Audit.X7.supported ids x →
    Audit.X7.supported ids y → (Audit.Sampling.matchOn ids y x = true ↔ x = y)
```

### 0943 · [Audit.O11.free_mcsp](../MCSPAudit/OCounter.lean#L58)

```lean
∀ {ids : Audit.Row},
  List.Nodup ids →
    ids ≠ [] →
      ∀ (inputs : List Audit.Bits) (s : Nat),
        ∃ o p,
          Audit.O11.onlyNand p ∧
            Audit.O11.S p = 0 ∧
              Audit.O11.arity p = 2 * Audit.O11.queries p ∧
                ∀ (x : Audit.Bits),
                  Audit.X7.supported ids x →
                    Audit.O11.eval o p x = Audit.Sampling.mcsp ids inputs s x
```

## OCutoff

[Module](../MCSPAudit/OCutoff.lean) · 1 named theorems

### 0944 · [Audit.O11.cutoff](../MCSPAudit/OCutoff.lean#L7)

```lean
∀ {N P b R B r F t h u k z : Nat} {D L : Int},
  0 < D →
    D ≤ L →
      z ≤ k →
        Audit.O11.Limit N P b R B r F t h u k z D L →
          (5 + 4 * F) * (20 * t + 9 + 1209 * k + 298336 * (k - z)) < 4 * N
```

## OForest

[Module](../MCSPAudit/OForest.lean) · 6 named theorems

### 0945 · [Audit.O11.tip](../MCSPAudit/OForest.lean#L23)

```lean
∀ (q : Audit.O11.Query) (s : Audit.Cut.Env) (x y : Audit.Bits),
  Audit.Cut.Sat x y (s y) (Audit.O11.fixArgs s q.args) ↔
    ∀ (i : Nat), i ∈ q.args → s y i = s x i
```

### 0946 · [Audit.O11.self_lock](../MCSPAudit/OForest.lean#L27)

```lean
∀ (q : Audit.O11.Query) (s : Audit.Cut.Env) (b : Audit.Cut.Link) (ts : Audit.Cut.Grove)
  (x : Audit.Bits),
  b.truth x = Audit.O11.val (Audit.O11.Inst.ask q) (s x) →
    Audit.Cut.Sat x x (Audit.O11.tick (Audit.O11.Inst.ask q) (s x)) ts →
      Audit.Cut.Sat x x (s x) (Audit.O11.lock q s b ts)
```

### 0947 · [Audit.O11.sound_lock](../MCSPAudit/OForest.lean#L39)

```lean
∀ (q : Audit.O11.Query) (s : Audit.Cut.Env) (b : Audit.Cut.Link) (ts : Audit.Cut.Grove)
  (x y : Audit.Bits),
  b.truth x = Audit.O11.val (Audit.O11.Inst.ask q) (s x) →
    Audit.Cut.Sat x y (s y) (Audit.O11.lock q s b ts) →
      Audit.Cut.Sat x y (Audit.O11.tick (Audit.O11.Inst.ask q) (s y)) ts
```

### 0948 · [Audit.O11.sound](../MCSPAudit/OForest.lean#L51)

```lean
∀ (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (p : Audit.O11.Prog) (i j : Nat)
  (s : Audit.Cut.Env) (x y : Audit.Bits),
  Audit.Cut.Sat x y (s y) (Audit.O11.growForest o w p i j s) →
    Audit.O11.eval o p (s y) = Audit.O11.eval o p (s x)
```

### 0949 · [Audit.O11.self](../MCSPAudit/OForest.lean#L66)

```lean
∀ (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (p : Audit.O11.Prog) (i j : Nat)
  (s : Audit.Cut.Env) (x : Audit.Bits),
  Audit.Cut.Sat x x (s x) (Audit.O11.growForest o w p i j s)
```

### 0950 · [Audit.O11.perm](../MCSPAudit/OForest.lean#L77)

```lean
∀ (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (p : Audit.O11.Prog) (i j : Nat)
  (s : Audit.Cut.Env),
  (Audit.Cut.inventory (Audit.O11.growForest o w p i j s)).Perm
    (Audit.Cut.source (Audit.O11.ordinary p) j)
```

## OFreeze

[Module](../MCSPAudit/OFreeze.lean) · 2 named theorems

### 0951 · [Audit.O11.freeze](../MCSPAudit/OFreeze.lean#L15)

```lean
∀ {Ω A tests : List Audit.Bits} {truth : Audit.Packing.Signal} {ids P : Audit.Row}
  {js : List Audit.Spec.Test.Column} {D : Int} {R b B r : Nat} {o : Audit.Program.Wire}
  {p : Audit.O11.Prog},
  Audit.X7.Checks A tests truth ids P R r →
    List.Nodup ids →
      Ω ⊆ A →
        A.length < 2 ^ (b + 1) →
          (∀ (x : Audit.Bits),
              x ∈ Ω → ∀ (y : Audit.Bits), y ∈ Ω → ∀ (i : Nat), x i ≠ y i → i ∈ ids) →
            Audit.Spec.Test.Data Ω ids js D →
              Audit.Spec.projects Ω ids (2 * B + 1) →
                2 ≤ r →
                  Audit.O11.live o p →
                    (∀ (x : Audit.Bits), x ∈ tests → Audit.O11.eval o p x = truth x) →
                      List.filter (Audit.O11.eval o p) Ω = Ω ∧
                        Audit.Guards.Uniform (List.filter (Audit.O11.eval o p) Ω) ∧
                          Audit.O11.Good Ω A o p ids P R b ∧
                            ∀ (v : Audit.Bits),
                              Audit.X7.Short ids r v →
                                ∃ x,
                                  Audit.O11.eval o p (Audit.Program.add x v) ≠
                                    Audit.O11.eval o p x
```

### 0952 · [Audit.O11.select](../MCSPAudit/OFreeze.lean#L59)

```lean
∀ {Ω A tests inputs : List Audit.Bits} {ids : Audit.Row} {js : List Audit.Spec.Test.Column}
  {d R b B r s e : Nat},
  Audit.Sampling.Plan ids inputs s R r b A tests →
    Audit.Sampling.Draws Ω ids inputs js s (2 * B + 1) d →
      2 ≤ r →
        ∀ (seeds : List Audit.O11.Coin),
          Audit.Sampling.testBound (List.length ids) inputs.length s R r * e < seeds.length →
            (∀ (x : Audit.Bits),
                Audit.X7.supported ids x →
                  List.countP
                      (fun c => Audit.O11.runCoin c x != Audit.Sampling.mcsp ids inputs s x)
                      seeds ≤
                    e) →
              ∃ c,
                c ∈ seeds ∧
                  List.filter (Audit.O11.runCoin c) Ω = Ω ∧
                    Audit.Guards.Uniform (List.filter (Audit.O11.runCoin c) Ω) ∧
                      Audit.O11.Good Ω A c.fst (Audit.O11.trimmed c) ids [] R b ∧
                        ∀ (v : Audit.Bits),
                          Audit.X7.Short ids r v →
                            ∃ x,
                              Audit.O11.eval c.fst (Audit.O11.trimmed c)
                                  (Audit.Program.add x v) ≠
                                Audit.O11.eval c.fst (Audit.O11.trimmed c) x
```

## OGain

[Module](../MCSPAudit/OGain.lean) · 1 named theorems

### 0953 · [Audit.O11.mcsp_gain](../MCSPAudit/OGain.lean#L14)

```lean
∀ {ids : Audit.Row} {R r b : Nat} {β F : Type} {inputs : List Audit.Bits}
  {s k n m h J M d u t j H B L : Nat} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F}
  {v : Fin m → Audit.Spec.Test.Column} {E : Audit.C8.Code (Fin m) β} {G : Audit.C8.Grid β},
  Audit.Sampling.Source ids inputs v k (2 * B + 1) K X →
    Audit.C8.Fast m h J M G E d →
      Audit.C8.Cost E n →
        Audit.Sampling.innerCost k n G.pts.length ≤ s →
          3 ≤ B →
            Audit.Sampling.countBound inputs.length s < 2 ^ (b + 1) →
              b * r < List.length ids →
                ∀ (seeds : List Audit.O11.Coin) {e M0 Q : Nat},
                  Audit.Sampling.testBound (List.length ids) inputs.length s R r * e <
                      seeds.length →
                    (∀ (x : Audit.Bits),
                        Audit.X7.supported ids x →
                          List.countP
                              (fun c =>
                                Audit.O11.runCoin c x != Audit.Sampling.mcsp ids inputs s x)
                              seeds ≤
                            e) →
                      (∀ (c : Audit.O11.Coin), c ∈ seeds → Audit.O11.S c.snd ≤ M0) →
                        (∀ (c : Audit.O11.Coin), c ∈ seeds → Audit.O11.arity c.snd ≤ Q) →
                          (∀ (c : Audit.O11.Coin),
                              c ∈ seeds →
                                ∀ (g : Audit.Repair.Guesses),
                                  (∀ (i : Nat), (g i).src ∈ ids) →
                                    List.flatMap Audit.Repair.addresses
                                        (Audit.O11.prepared11 c.fst (Audit.O11.trimmed c) g
                                          B) ⊆
                                      ids) →
                            2 ≤ R →
                              2 ≤ r →
                                2 * j ≤ r →
                                  List.length ids < L ^ j →
                                    1 ≤ L →
                                      Audit.O11.Limit (List.length ids) 0 b R B r L t H u Q 0
                                          (↑d) (Audit.Spec.mass (Audit.C8.columns G E v)) →
                                        2 * List.length ids + t < M0
```

## OLedger

[Module](../MCSPAudit/OLedger.lean) · 2 named theorems

### 0954 · [Audit.O11.grove_counts](../MCSPAudit/OLedger.lean#L5)

```lean
∀ (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (x y : Audit.Bits) (p : Audit.O11.Prog)
  (i j : Nat) (s : Audit.Cut.Env),
  Audit.O11.live o p →
    have ts := Audit.O11.growForest o w p i j s;
    (Audit.Repair.inputs x).sum x x (s x) (s x) ts ≤ 2 * Audit.O11.mistakesAt o w x p i s ∧
      (Audit.Repair.roots x).sum x x (s x) (s x) ts ≤ Audit.O11.mistakesAt o w x p i s ∧
        Audit.Repair.pins.sum x x (s x) (s x) ts ≤ 3 * Audit.O11.queries p ∧
          Audit.Repair.excepts.sum x x (s x) (s x) ts =
              1 + Audit.O11.arity p + Audit.O11.queries p ∧
            Audit.Repair.losses.sum x y (s x) (s y) ts = Audit.O11.losses p (s x) (s y)
```

### 0955 · [Audit.O11.accounts11](../MCSPAudit/OLedger.lean#L60)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses),
  Audit.O11.live o p →
    ∀ {B : Nat},
      0 < B →
        ∀ (x y : Audit.Bits),
          have ts := Audit.O11.prepared11 o p w B;
          (Audit.Repair.inputs x).sum x x x x ts ≤ 2 * Audit.O11.U0 o p w x ∧
            (Audit.Repair.roots x).sum x x x x ts ≤ Audit.O11.U0 o p w x ∧
              Audit.Repair.pins.sum x x x x ts ≤ Audit.O11.H11 o p w B ∧
                Audit.Repair.excepts.sum x x x x ts ≤ Audit.O11.H11 o p w B + 1 ∧
                  Audit.Repair.losses.sum x y x y ts = Audit.O11.losses p x y
```

## OMain

[Module](../MCSPAudit/OMain.lean) · 1 named theorems

### 0956 · [Audit.O11.mcsp_transfer](../MCSPAudit/OMain.lean#L14)

```lean
∀ {ids : Audit.Row} {R r b : Nat} {β F : Type} {inputs : List Audit.Bits}
  {s k n w m h J M d u t j H B L : Nat} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F}
  {v : Fin m → Audit.Spec.Test.Column} {E : Audit.C8.Code (Fin m) β} {G : Audit.C8.Grid β},
  Audit.Sampling.Source ids inputs v k (2 * B + 1) K X →
    Audit.C8.Fast m h J M G E d →
      Audit.C8.Cost E n →
        Audit.Sampling.innerCost k n G.pts.length ≤ s →
          3 ≤ B →
            Audit.Sampling.countBound inputs.length s < 2 ^ (b + 1) →
              b * r < List.length ids →
                ∀ (seeds : List Audit.O11.Coin) {e M0 Q : Nat},
                  Audit.Sampling.testBound (List.length ids) inputs.length s R r * e <
                      seeds.length →
                    (∀ (x : Audit.Bits),
                        Audit.X7.supported ids x →
                          List.countP
                              (fun c =>
                                Audit.O11.runCoin c x != Audit.Sampling.mcsp ids inputs s x)
                              seeds ≤
                            e) →
                      (∀ (c : Audit.O11.Coin), c ∈ seeds → Audit.O11.S c.snd ≤ M0) →
                        (∀ (c : Audit.O11.Coin), c ∈ seeds → Audit.O11.arity c.snd ≤ Q) →
                          (∀ (c : Audit.O11.Coin),
                              c ∈ seeds →
                                ∀ (g : Audit.Repair.Guesses),
                                  (∀ (i : Nat), (g i).src ∈ ids) →
                                    List.flatMap Audit.Repair.addresses
                                        (Audit.O11.prepared11 c.fst (Audit.O11.trimmed c) g
                                          B) ⊆
                                      ids) →
                            2 ≤ R →
                              2 ≤ r →
                                2 * j ≤ r →
                                  List.length ids < L ^ j →
                                    1 ≤ L →
                                      Audit.X7.Threshold (List.length ids) 0 b R B r L (t + w)
                                          H u (↑d)
                                          (Audit.Spec.mass (Audit.C8.columns G E v)) →
                                        299545 * Q ≤ 99732 * w → 2 * List.length ids + t < M0
```

## OMargin

[Module](../MCSPAudit/OMargin.lean) · 2 named theorems

### 0957 · [Audit.O11.exact_debit](../MCSPAudit/OMargin.lean#L19)

```lean
∀ (N P b R B r F t h u v k z : Nat) (D L : Int),
  z ≤ k →
    2 * N + t < B * (h + 1) →
      2 * (2 * N + t + k) * b < (u + 1) * (u + 1) →
        (Audit.O11.Limit N P b R B r F t h u k z D L ↔
          Audit.O11.debit r F k z u v D L < Audit.O11.margin N P b R r F t h v D L)
```

### 0958 · [Audit.O11.baseline](../MCSPAudit/OMargin.lean#L29)

```lean
∀ (N P b R B r F t h u : Nat) (D L : Int),
  Audit.O11.Limit N P b R B r F t h u 0 0 D L ↔ Audit.X7.Threshold N P b R B r F t h u D L
```

## OMeter

[Module](../MCSPAudit/OMeter.lean) · 5 named theorems

### 0959 · [Audit.O11.uses_fix](../MCSPAudit/OMeter.lean#L5)

```lean
∀ (s : Audit.Cut.Env) (l : Audit.Row) (k : Nat),
  Audit.Cut.uses k (Audit.O11.fixArgs s l) = List.count k l
```

### 0960 · [Audit.O11.refs](../MCSPAudit/OMeter.lean#L13)

```lean
∀ (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (p : Audit.O11.Prog) (i j : Nat)
  (s : Audit.Cut.Env) (k : Nat),
  Audit.Cut.uses k (Audit.O11.growForest o w p i j s) = List.count k (Audit.O11.usesIn o p)
```

### 0961 · [Audit.O11.ordinary_meter](../MCSPAudit/OMeter.lean#L40)

```lean
∀ (m : Audit.Repair.Meter) (o : Audit.Program.Wire) (w : Audit.Repair.Guesses)
  (p : Audit.O11.Prog) (g : Audit.Program.Op) (i j : Nat) (s : Audit.Cut.Env)
  (x y : Audit.Bits),
  m.sum x y (s x) (s y) (Audit.O11.growForest o w (Audit.O11.Inst.bin g :: p) i j s) =
    m.sum x y (Audit.Program.step g (s x)) (Audit.Program.step g (s y))
          (Audit.O11.growForest o w p (i + 1) (j + 1) fun z => Audit.Program.step g (s z)) +
        Audit.Repair.gateFee m g (s x) (s y) +
      if Audit.O11.fan o (Audit.O11.Inst.bin g) p = 1 then 0
      else
        Audit.O11.fan o (Audit.O11.Inst.bin g) p *
            m.leaf (Audit.O11.hintW w i (Audit.O11.Inst.bin g) s) +
          m.target (Audit.O11.hintW w i (Audit.O11.Inst.bin g) s)
```

### 0962 · [Audit.O11.meter_fixed](../MCSPAudit/OMeter.lean#L52)

```lean
∀ (m : Audit.Repair.Meter) (c : Nat),
  (∀ (t : Audit.Bits → Bool), m.target { truth := t, guess := none } = c) →
    ∀ (s : Audit.Cut.Env) (x y : Audit.Bits) (l : Audit.Row),
      m.sum x y (s x) (s y) (Audit.O11.fixArgs s l) = List.length l * c
```

### 0963 · [Audit.O11.oracle_meter](../MCSPAudit/OMeter.lean#L61)

```lean
∀ (m : Audit.Repair.Meter) (c : Nat),
  (∀ (t : Audit.Bits → Bool), m.target { truth := t, guess := none } = c) →
    ∀ (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (p : Audit.O11.Prog)
      (q : Audit.O11.Query) (i j : Nat) (s : Audit.Cut.Env) (x y : Audit.Bits),
      m.sum x y (s x) (s y) (Audit.O11.growForest o w (Audit.O11.Inst.ask q :: p) i j s) =
        m.sum x y (Audit.O11.tick (Audit.O11.Inst.ask q) (s x))
              (Audit.O11.tick (Audit.O11.Inst.ask q) (s y))
              (Audit.O11.growForest o w p (i + 1) j fun z =>
                Audit.O11.tick (Audit.O11.Inst.ask q) (s z)) +
            (Audit.O11.fan o (Audit.O11.Inst.ask q) p + 1) *
              m.leaf (Audit.O11.answer o w q p i s) +
          (List.length q.args + 1) * c
```

## ONand

[Module](../MCSPAudit/ONand.lean) · 9 named theorems

### 0964 · [Audit.O11.execute_cat](../MCSPAudit/ONand.lean#L14)

```lean
∀ (p q : Audit.O11.Prog) (x : Audit.Bits),
  Audit.O11.execute (p ++ q) x = Audit.O11.execute q (Audit.O11.execute p x)
```

### 0965 · [Audit.O11.execute_eval](../MCSPAudit/ONand.lean#L17)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (x : Audit.Bits),
  Audit.O11.eval o p x = o.read (Audit.O11.execute p x)
```

### 0966 · [Audit.O11.nand_cost](../MCSPAudit/ONand.lean#L20)

```lean
∀ {p : Audit.O11.Prog},
  Audit.O11.onlyNand p →
    Audit.O11.S p = 0 ∧
      Audit.O11.arity p = 2 * Audit.O11.queries p ∧ Audit.O11.queries p = List.length p
```

### 0967 · [Audit.O11.wire_free](../MCSPAudit/ONand.lean#L35)

```lean
∀ {ids : Audit.Row} {i : Nat}, i ∈ ids → Audit.O11.Free ids fun x => x i
```

### 0968 · [Audit.O11.raw_wire](../MCSPAudit/ONand.lean#L42)

```lean
∀ {ids : Audit.Row} {i : Nat}, i ∈ ids → Audit.O11.Easy ids fun x => x i
```

### 0969 · [Audit.O11.Easy.nand](../MCSPAudit/ONand.lean#L45)

```lean
∀ {ids : Audit.Row} {f g : Audit.Packing.Signal},
  Audit.O11.Easy ids f → Audit.O11.Easy ids g → Audit.O11.Easy ids fun x => !(f x && g x)
```

### 0970 · [Audit.O11.Easy.inv](../MCSPAudit/ONand.lean#L70)

```lean
∀ {ids : Audit.Row} {f : Audit.Packing.Signal},
  Audit.O11.Easy ids f → Audit.O11.Easy ids fun x => !f x
```

### 0971 · [Audit.O11.Easy.conj](../MCSPAudit/ONand.lean#L72)

```lean
∀ {ids : Audit.Row} {f g : Audit.Packing.Signal},
  Audit.O11.Easy ids f → Audit.O11.Easy ids g → Audit.O11.Easy ids fun x => f x && g x
```

### 0972 · [Audit.O11.Easy.disj](../MCSPAudit/ONand.lean#L74)

```lean
∀ {ids : Audit.Row} {f g : Audit.Packing.Signal},
  Audit.O11.Easy ids f → Audit.O11.Easy ids g → Audit.O11.Easy ids fun x => f x || g x
```

## OPair

[Module](../MCSPAudit/OPair.lean) · 6 named theorems

### 0973 · [Audit.O11.mix_step](../MCSPAudit/OPair.lean#L8)

```lean
∀ (g : Audit.O11.Inst) (x y : Audit.Bits) (f : Nat → Nat) (z : Nat) (c : Bool)
  (d : Audit.Bits),
  Audit.Packing.solves c (Audit.O11.rules g x y f z) d →
    Audit.O11.tick g (Audit.Packing.mix c d f x y) =
      Audit.Packing.mix c d (Audit.O11.upd g f z) (Audit.O11.tick g x) (Audit.O11.tick g y)
```

### 0974 · [Audit.O11.dom_next](../MCSPAudit/OPair.lean#L18)

```lean
∀ (g : Audit.O11.Inst) (x y : Audit.Bits) (f : Nat → Nat) (v : List Nat) (z : Nat),
  Audit.Packing.domain x y f v →
    Audit.Packing.domain (Audit.O11.tick g x) (Audit.O11.tick g y) (Audit.O11.upd g f z)
      (Audit.O11.grow v g x y z)
```

### 0975 · [Audit.O11.root_next](../MCSPAudit/OPair.lean#L31)

```lean
∀ (g : Audit.O11.Inst) (x y : Audit.Bits) (f : Nat → Nat) (v : List Nat) (z : Nat),
  Audit.Packing.domain x y f v →
    ∀ (c : Bool) (d : Audit.Bits),
      Audit.Packing.solves c (Audit.O11.rules g x y f z) d →
        Audit.Packing.vanishes d v → Audit.Packing.vanishes d (Audit.O11.grow v g x y z)
```

### 0976 · [Audit.O11.buildNetwork](../MCSPAudit/OPair.lean#L61)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (x y : Audit.Bits) (f : Nat → Nat)
  (v : List Nat),
  v.Nodup →
    Audit.Packing.domain x y f v →
      Audit.O11.eval o p y = Audit.O11.eval o p x → ∃ w rs, Audit.O11.Network o p x y f v w rs
```

### 0977 · [Audit.O11.pack_both](../MCSPAudit/OPair.lean#L111)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (x y : Audit.Bits) (ids : List Nat),
  ids.Nodup →
    (∀ (i : Nat), x i ≠ y i → i ∈ ids) →
      Audit.O11.eval o p y = Audit.O11.eval o p x →
        ∃ rs xs ys, Audit.O11.Moves2 o p x y ids rs xs ys
```

### 0978 · [Audit.O11.pair](../MCSPAudit/OPair.lean#L134)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (x y : Audit.Bits) (ids P : List Nat)
  (A : List Audit.Bits) (R b s : Nat),
  ids.Nodup →
    (∀ (i : Nat), x i ≠ y i → i ∈ ids) →
      x ∈ A →
        y ∈ A →
          Audit.O11.eval o p x = true →
            Audit.O11.eval o p y = true →
              (Audit.Packing.ShortLocal A ids P R fun z => Audit.O11.eval o p z = true) →
                A.length < 2 ^ (b + 1) →
                  2 * (Audit.O11.S p + Audit.O11.arity p) * b < (s + 1) * (s + 1) →
                    2 * Audit.Packing.dist ids x y + Audit.O11.changedOut p x y +
                        Audit.O11.losses p x y ≤
                      Audit.O11.Dcost p x y + Audit.O11.excess p +
                        Audit.Packing.K ids.length P.length R b s
```

## OPhysical

[Module](../MCSPAudit/OPhysical.lean) · 6 named theorems

### 0979 · [Audit.O11.size_cuts11](../MCSPAudit/OPhysical.lean#L11)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses) {B : Nat},
  0 < B →
    Audit.Cut.Bounded B (Audit.O11.prepared11 o p w B) ∧
      B * ((Audit.O11.prepared11 o p w B).length - List.length (Audit.O11.initial11 o p w)) ≤
        Audit.O11.S p
```

### 0980 · [Audit.O11.physical11](../MCSPAudit/OPhysical.lean#L25)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      Audit.Cut.Exact (Audit.O11.ordinary p) (Audit.O11.emitForest o p w B x)
        (Audit.Cut.traceIds x (Audit.O11.prepared11 o p w B))
```

### 0981 · [Audit.O11.preserve11](../MCSPAudit/OPhysical.lean#L31)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses) {B : Nat},
  0 < B →
    ∀ (x y : Audit.Bits),
      (∀ (part : Audit.Part),
          part ∈ Audit.O11.emitForest o p w B x → Audit.Part.holds x y part) →
        Audit.O11.eval o p y = Audit.O11.eval o p x
```

### 0982 · [Audit.O11.physical_reduced11](../MCSPAudit/OPhysical.lean#L41)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      Audit.Forest.cost (Audit.O11.reduced11 o p w B x) +
          Audit.Program.ands (Audit.O11.ordinary p) ≤
        Audit.O11.S p
```

### 0983 · [Audit.O11.glue_reduced11](../MCSPAudit/OPhysical.lean#L49)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      Audit.O11.eval o p x = true →
        ∀ (y : Audit.Bits),
          (∀ (a : Audit.Part), a ∈ Audit.O11.reduced11 o p w B x → Audit.Part.holds x y a) →
            Audit.O11.eval o p y = true
```

### 0984 · [Audit.O11.anchored11](../MCSPAudit/OPhysical.lean#L56)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses) {B : Nat},
  0 < B →
    ∀ (A : List Audit.Bits) (ids : List Nat) (b : Nat),
      (Audit.Local A ids fun x => Audit.O11.eval o p x = true) →
        A.length ≤ 2 ^ b →
          ids.Nodup →
            ∀ (x : Audit.Bits),
              x ∈ A →
                Audit.O11.eval o p x = true →
                  ∀ (R : Audit.Reducer),
                    2 * ids.length + Audit.Program.ands (Audit.O11.ordinary p) ≤
                      Audit.O11.S p + 2 * b +
                            3 * Audit.Forest.comparisons (Audit.O11.reduced11 o p w B x) +
                          22 * Audit.Forest.marks (Audit.O11.reduced11 o p w B x) +
                        2 * Audit.Forest.extra (Audit.O11.reduced11 o p w B x) R x
```

## OSix

[Module](../MCSPAudit/OSix.lean) · 8 named theorems

### 0985 · [Audit.O11.slot_count11](../MCSPAudit/OSix.lean#L5)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (adv : Audit.Repair.Guesses) {B : Nat},
  0 < B →
    (Audit.Cut.pool (Audit.O11.prepared11 o p adv B)).length =
      Audit.Program.ands (Audit.O11.ordinary p)
```

### 0986 · [Audit.O11.distinct_charges11](../MCSPAudit/OSix.lean#L16)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (adv : Audit.Repair.Guesses) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      ∃ bs,
        List.Perm bs (Audit.Cut.book (Audit.O11.prepared11 o p adv B)) ∧
          (List.map Prod.fst bs).Nodup ∧
            (List.map Prod.fst bs).Perm
                (List.map Prod.fst
                  (List.filter Prod.snd (Audit.Cut.source (Audit.O11.ordinary p) 0))) ∧
              Audit.Guards.Fits x (Audit.Guards.receipts x (Audit.O11.reduced11 o p adv B x))
                (List.map Prod.snd bs)
```

### 0987 · [Audit.O11.reduced_route11](../MCSPAudit/OSix.lean#L36)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (adv : Audit.Repair.Guesses) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      Audit.Cut.Cover x (Audit.Guards.receipts x (Audit.O11.reduced11 o p adv B x))
        (Audit.Cut.pool (Audit.O11.prepared11 o p adv B))
```

### 0988 · [Audit.O11.tail_bound11](../MCSPAudit/OSix.lean#L43)

```lean
∀ (Ω : List Audit.Bits) (o : Audit.Program.Wire) (p : Audit.O11.Prog)
  (adv : Audit.Repair.Guesses) {B : Nat},
  0 < B →
    Audit.Guards.Uniform Ω →
      Audit.Cut.Realizes Ω (Audit.O11.prepared11 o p adv B) B →
        (16 *
            Audit.total Ω fun x =>
              Audit.Forest.extra (Audit.O11.reduced11 o p adv B x) Audit.Guards.topDown x) ≤
          Ω.length * Audit.Program.ands (Audit.O11.ordinary p)
```

### 0989 · [Audit.O11.sectionSix11](../MCSPAudit/OSix.lean#L73)

```lean
∀ (Ω A : List Audit.Bits) (ids : List Nat) (o : Audit.Program.Wire) (prog : Audit.O11.Prog)
  (w : Audit.Repair.Guesses) (B N p b τ : Nat),
  Audit.O11.live o prog →
    0 < B →
      0 < Ω.length →
        Audit.Guards.Uniform Ω →
          Audit.Repair.Projections Ω (Audit.O11.prepared11 o prog w B) B →
            2 * Audit.Guards.pairSum Ω (Audit.O11.losses prog) ≤ Ω.length * (Ω.length * τ) →
              Ω ⊆ A →
                (Audit.Local A ids fun x => Audit.O11.eval o prog x = true) →
                  A.length ≤ 2 ^ b →
                    ids.Nodup →
                      N ≤ ids.length + p →
                        (∀ (x : Audit.Bits), x ∈ Ω → Audit.O11.eval o prog x = true) →
                          7 * (Ω.length * Audit.Program.ands (Audit.O11.ordinary prog)) +
                              16 * (Ω.length * N) ≤
                            8 *
                              (Ω.length * Audit.O11.S prog +
                                        2 * (Ω.length * p + Ω.length * b) +
                                      3 * Ω.length +
                                    25 * (Ω.length * Audit.O11.H11 o prog w B) +
                                  44 * (Ω.length * τ) +
                                238 * Audit.total Ω (Audit.O11.U0 o prog w))
```

### 0990 · [Audit.O11.combined11](../MCSPAudit/OSix.lean#L100)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {prog : Audit.O11.Prog} {ids P : List Nat}
  {R b : Nat},
  Audit.O11.Good Ω A o prog ids P R b →
    2 ≤ R →
      ∀ (w : Audit.Repair.Guesses) (B : Nat),
        0 < B →
          Audit.Guards.Uniform Ω →
            Audit.Repair.Projections Ω (Audit.O11.prepared11 o prog w B) B →
              have k := Audit.O11.penalty prog ids.length P.length R b;
              have τ :=
                Audit.Packing.slack (Audit.O11.S prog + Audit.O11.excess prog) ids.length k;
              7 * (Ω.length * Audit.Program.ands (Audit.O11.ordinary prog)) +
                  16 * (Ω.length * ids.length) ≤
                8 *
                  (Ω.length * Audit.O11.S prog +
                            2 *
                              (Ω.length * P.length +
                                Ω.length * Audit.Packing.columnBits A.length b) +
                          3 * Ω.length +
                        25 * (Ω.length * Audit.O11.H11 o prog w B) +
                      44 * (Ω.length * τ) +
                    238 * Audit.total Ω (Audit.O11.U0 o prog w))
```

### 0991 · [Audit.O11.spec_errors](../MCSPAudit/OSix.lean#L125)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {ids P : List Nat} {R b : Nat}
  {js : List Audit.Spec.Test.Column} {D : Int} {p : Audit.O11.Prog},
  Audit.O11.Good Ω A o p ids P R b →
    Audit.Spec.Test.Data Ω ids js D →
      ids ≠ [] →
        ∀ {r : Nat},
          Audit.Spec.projects Ω ids r →
            6 ≤ r →
              have k := Audit.O11.penalty p ids.length P.length R b;
              have τ := Audit.Packing.slack (Audit.O11.S p + Audit.O11.excess p) ids.length k;
              ∃ w,
                (∀ (j : Nat), (w j).src ∈ ids) ∧
                  D * ↑(Audit.total Ω (Audit.O11.U0 o p w)) ≤
                    26 * Audit.Spec.mass Ω * Audit.Spec.mass js * ↑τ
```

### 0992 · [Audit.O11.spec_six](../MCSPAudit/OSix.lean#L137)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {ids P : List Nat} {R b : Nat}
  {js : List Audit.Spec.Test.Column} {D : Int} {p : Audit.O11.Prog},
  Audit.O11.Good Ω A o p ids P R b →
    Audit.Spec.Test.Data Ω ids js D →
      ids ≠ [] →
        ∀ {B : Nat},
          3 ≤ B →
            Audit.Spec.projects Ω ids (2 * B + 1) →
              2 ≤ R →
                (∀ (w : Audit.Repair.Guesses),
                    (∀ (j : Nat), (w j).src ∈ ids) →
                      List.flatMap Audit.Repair.addresses (Audit.O11.prepared11 o p w B) ⊆
                        ids) →
                  have k := Audit.O11.penalty p ids.length P.length R b;
                  have τ :=
                    Audit.Packing.slack (Audit.O11.S p + Audit.O11.excess p) ids.length k;
                  ∃ w,
                    (∀ (j : Nat), (w j).src ∈ ids) ∧
                      D * ↑(Audit.total Ω (Audit.O11.U0 o p w)) ≤
                          26 * Audit.Spec.mass Ω * Audit.Spec.mass js * ↑τ ∧
                        D *
                            (7 * ↑(Ω.length * Audit.Program.ands (Audit.O11.ordinary p)) +
                              16 * ↑(Ω.length * ids.length)) ≤
                          8 *
                            (D *
                                ↑(Ω.length * Audit.O11.S p +
                                          2 *
                                            (Ω.length * P.length +
                                              Ω.length *
                                                Audit.Packing.columnBits A.length b) +
                                        3 * Ω.length +
                                      25 * (Ω.length * Audit.O11.H11 o p w B) +
                                    44 * (Ω.length * τ)) +
                              6188 * Audit.Spec.mass Ω * Audit.Spec.mass js * ↑τ)
```

## OThree

[Module](../MCSPAudit/OThree.lean) · 8 named theorems

### 0993 · [Audit.O11.sat_self11](../MCSPAudit/OThree.lean#L13)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses) {B : Nat},
  0 < B → ∀ (x : Audit.Bits), Audit.Cut.Sat x x x (Audit.O11.prepared11 o p w B)
```

### 0994 · [Audit.O11.marks11](../MCSPAudit/OThree.lean#L17)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses),
  Audit.O11.live o p →
    ∀ {B : Nat},
      0 < B →
        ∀ (x : Audit.Bits),
          Audit.O11.M11 o p w B x ≤
            Audit.O11.H11 o p w B + Audit.O11.J11 o p w B + 2 * Audit.O11.U0 o p w x
```

### 0995 · [Audit.O11.pointwise_cmp11](../MCSPAudit/OThree.lean#L25)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses),
  Audit.O11.live o p →
    ∀ {B : Nat},
      0 < B →
        ∀ (x : Audit.Bits),
          Audit.O11.C11 o p w B x ≤
            Audit.O11.H11 o p w B + 1 + Audit.Repair.originals (Audit.O11.prepared11 o p w B)
```

### 0996 · [Audit.O11.failure_budget11](../MCSPAudit/OThree.lean#L33)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses),
  Audit.O11.live o p →
    ∀ {B : Nat},
      0 < B →
        ∀ (x : Audit.Bits),
          Audit.Repair.failures (Audit.O11.prepared11 o p w B) x ≤ 3 * Audit.O11.U0 o p w x
```

### 0997 · [Audit.O11.comparisons11](../MCSPAudit/OThree.lean#L40)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses),
      Audit.O11.live o p →
        ∀ {B : Nat},
          0 < B →
            Audit.Repair.Supported Ω (Audit.O11.prepared11 o p w B) →
              Audit.total Ω (Audit.O11.C11 o p w B) ≤
                Ω.length * (Audit.O11.H11 o p w B + 1) +
                  6 * Audit.total Ω (Audit.O11.U0 o p w)
```

### 0998 · [Audit.O11.raw_hits11](../MCSPAudit/OThree.lean#L54)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses),
      Audit.O11.live o p →
        ∀ {B : Nat},
          0 < B →
            Audit.Repair.Supported Ω (Audit.O11.prepared11 o p w B) →
              Ω.length * Ω.length * Audit.O11.J11 o p w B ≤
                4 * Audit.Guards.pairSum Ω (Audit.O11.losses p) +
                  8 * (Ω.length * Audit.total Ω (Audit.O11.U0 o p w))
```

### 0999 · [Audit.O11.hits11](../MCSPAudit/OThree.lean#L75)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    0 < Ω.length →
      ∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses),
        Audit.O11.live o p →
          ∀ {B : Nat},
            0 < B →
              Audit.Repair.Supported Ω (Audit.O11.prepared11 o p w B) →
                ∀ (τ : Nat),
                  2 * Audit.Guards.pairSum Ω (Audit.O11.losses p) ≤
                      Ω.length * (Ω.length * τ) →
                    Ω.length * Audit.O11.J11 o p w B ≤
                      2 * (Ω.length * τ) + 8 * Audit.total Ω (Audit.O11.U0 o p w)
```

### 1000 · [Audit.O11.three11](../MCSPAudit/OThree.lean#L86)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    0 < Ω.length →
      ∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (w : Audit.Repair.Guesses),
        Audit.O11.live o p →
          ∀ {B : Nat},
            0 < B →
              Audit.Repair.Projections Ω (Audit.O11.prepared11 o p w B) B →
                ∀ (τ : Nat),
                  2 * Audit.Guards.pairSum Ω (Audit.O11.losses p) ≤
                      Ω.length * (Ω.length * τ) →
                    (∀ (x : Audit.Bits),
                        Audit.O11.M11 o p w B x ≤
                          Audit.O11.H11 o p w B + Audit.O11.J11 o p w B +
                            2 * Audit.O11.U0 o p w x) ∧
                      Audit.total Ω (Audit.O11.C11 o p w B) ≤
                          Ω.length * (Audit.O11.H11 o p w B + 1) +
                            6 * Audit.total Ω (Audit.O11.U0 o p w) ∧
                        Ω.length * Audit.O11.J11 o p w B ≤
                          2 * (Ω.length * τ) + 8 * Audit.total Ω (Audit.O11.U0 o p w)
```

## OThreshold

[Module](../MCSPAudit/OThreshold.lean) · 2 named theorems

### 1001 · [Audit.O11.joint11](../MCSPAudit/OThreshold.lean#L16)

```lean
∀ {N S a s r F t k : Nat} {D C : Int},
  0 < D →
    Audit.X7.Bound N s (2 * a + k + 1) r F →
      s + a = S →
        D * (7 * ↑a + 16 * ↑N) ≤ 8 * (D * ↑S + C) →
          S ≤ 2 * N + t →
            4 * D * (↑r + 1) * ↑N ≤
              (5 + 4 * ↑F) * ((↑r + 1) * (D * (20 * ↑t + 9 + 9 * ↑k) + 16 * C) + 8 * D * ↑N)
```

### 1002 · [Audit.O11.and_count11](../MCSPAudit/OThreshold.lean#L34)

```lean
∀ {Ω A : List Audit.Bits} {ids P : Audit.Row} {js : List Audit.Spec.Test.Column} {D : Int}
  {o : Audit.Program.Wire} {p : Audit.O11.Prog} {R b B : Nat},
  Audit.O11.Good Ω A o p ids P R b →
    Audit.Spec.Test.Data Ω ids js D →
      ids ≠ [] →
        3 ≤ B →
          Audit.Spec.projects Ω ids (2 * B + 1) →
            2 ≤ R →
              (∀ (w : Audit.Repair.Guesses),
                  (∀ (j : Nat), (w j).src ∈ ids) →
                    List.flatMap Audit.Repair.addresses (Audit.O11.prepared11 o p w B) ⊆
                      ids) →
                have k := Audit.O11.penalty p (List.length ids) (List.length P) R b;
                have τ :=
                  Audit.Packing.slack (Audit.O11.S p + Audit.O11.excess p) (List.length ids)
                    k;
                ∃ h,
                  B * h ≤ Audit.O11.S p ∧
                    D *
                        (7 * ↑(Audit.Program.ands (Audit.O11.ordinary p)) +
                          16 * ↑(List.length ids)) ≤
                      8 *
                        (D * ↑(Audit.O11.S p) +
                          Audit.X7.cost D (Audit.Spec.mass js) (List.length P)
                            (Audit.Packing.columnBits A.length b)
                            (h + Audit.O11.arity p + 2 * Audit.O11.queries p) τ)
```

## OTie

[Module](../MCSPAudit/OTie.lean) · 5 named theorems

### 1003 · [Audit.O11.star_len](../MCSPAudit/OTie.lean#L9)

```lean
∀ (l : Audit.Row),
  List.length (Audit.O11.star l) = List.length l - 1 ∧
    (Audit.Packing.pins (Audit.O11.star l)).length = 2 * (List.length l - 1)
```

### 1004 · [Audit.O11.star_one](../MCSPAudit/OTie.lean#L25)

```lean
∀ (l : Audit.Row) (c : Bool) (d : Audit.Bits),
  Audit.Packing.solves c (Audit.O11.star l) d → ∃ b, ∀ (i : Nat), i ∈ l → d i = b
```

### 1005 · [Audit.O11.tie_value](../MCSPAudit/OTie.lean#L43)

```lean
∀ (g : Audit.O11.Inst) (x y : Audit.Bits) (f : Nat → Nat) (z : Nat) (c : Bool)
  (d : Audit.Bits),
  Audit.Packing.solves c (Audit.O11.star (Audit.O11.labels g x y f z)) d →
    Audit.O11.val g (Audit.Packing.mix c d f x y) =
      Audit.Packing.pick c (d z) (Audit.O11.val g x) (Audit.O11.val g y)
```

### 1006 · [Audit.O11.next_val](../MCSPAudit/OTie.lean#L62)

```lean
∀ (g : Audit.O11.Inst) (x y : Audit.Bits) (f : Nat → Nat) (z : Nat) (c : Bool)
  (d : Audit.Bits),
  Audit.Packing.solves c (Audit.O11.rules g x y f z) d →
    Audit.O11.val g (Audit.Packing.mix c d f x y) =
      Audit.Packing.pick c (d z) (Audit.O11.val g x) (Audit.O11.val g y)
```

### 1007 · [Audit.O11.rule_budget](../MCSPAudit/OTie.lean#L69)

```lean
∀ (g : Audit.O11.Inst) (x y : Audit.Bits) (f : Nat → Nat) (z : Nat),
  (List.length (Audit.O11.rules g x y f z) ≤
      List.length g.args - 1 +
        match g with
        | Audit.O11.Inst.bin g => 0
        | Audit.O11.Inst.ask q => 1) ∧
    (Audit.Packing.pins (Audit.O11.rules g x y f z)).length + Audit.O11.inc g x y ≤
      Audit.Packing.dist g.args x y +
          Audit.Packing.diff (Audit.O11.val g x) (Audit.O11.val g y) +
        Audit.O11.toll g
```

## OTransfer

[Module](../MCSPAudit/OTransfer.lean) · 3 named theorems

### 1008 · [Audit.O11.swap](../MCSPAudit/OTransfer.lean#L8)

```lean
∀ {N P b R B r F t h u k z w : Nat} {D L : Int},
  z ≤ k →
    k ≤ w →
      (2521 * D + 297024 * L) * ↑k - (1312 * D + 297024 * L) * ↑z ≤
          (724 * D + 99008 * L) * ↑w →
        Audit.X7.Threshold N P b R B r F (t + w) h u D L →
          Audit.O11.Limit N P b R B r F t h u k z D L
```

### 1009 · [Audit.O11.shift](../MCSPAudit/OTransfer.lean#L26)

```lean
∀ {N P b R B r F t h u k z w : Nat} {D L : Int},
  0 < D →
    D ≤ L →
      z ≤ k →
        k ≤ w →
          299545 * k ≤ 99732 * w + 298336 * z →
            Audit.X7.Threshold N P b R B r F (t + w) h u D L →
              Audit.O11.Limit N P b R B r F t h u k z D L
```

### 1010 · [Audit.O11.transfer](../MCSPAudit/OTransfer.lean#L38)

```lean
∀ {N P b R B r F t h u k : Nat} {D L : Int},
  0 < D →
    D ≤ L →
      Audit.X7.Threshold N P b R B r F (t + 4 * k) h u D L →
        Audit.O11.Limit N P b R B r F t h u k 0 D L
```

## OTrim

[Module](../MCSPAudit/OTrim.lean) · 2 named theorems

### 1011 · [Audit.O11.depends](../MCSPAudit/OTrim.lean#L12)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (x y : Audit.Bits),
  (∀ (i : Nat), i ∈ Audit.O11.usesIn o p → x i = y i) →
    Audit.O11.eval o p x = Audit.O11.eval o p y
```

### 1012 · [Audit.O11.clean_spec](../MCSPAudit/OTrim.lean#L26)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog),
  Audit.O11.live o (Audit.O11.clean o p) ∧
    Audit.O11.S (Audit.O11.clean o p) ≤ Audit.O11.S p ∧
      Audit.O11.arity (Audit.O11.clean o p) ≤ Audit.O11.arity p ∧
        ∀ (x : Audit.Bits), Audit.O11.eval o (Audit.O11.clean o p) x = Audit.O11.eval o p x
```

## OWires

[Module](../MCSPAudit/OWires.lean) · 5 named theorems

### 1013 · [Audit.O11.rewrite_count](../MCSPAudit/OWires.lean#L4)

```lean
∀ (g : Audit.O11.Inst) (us : List Nat) (x y : Audit.Bits),
  (Audit.Packing.unusedBy g.dst us).length + List.count g.dst us = us.length ∧
    Audit.Packing.dist us (Audit.O11.tick g x) (Audit.O11.tick g y) =
      Audit.Packing.dist (Audit.Packing.unusedBy g.dst us) x y +
        List.count g.dst us * Audit.Packing.diff (Audit.O11.val g x) (Audit.O11.val g y)
```

### 1014 · [Audit.O11.physical](../MCSPAudit/OWires.lean#L25)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog),
  Audit.O11.live o p →
    ∀ (x y : Audit.Bits),
      List.length (Audit.O11.usesIn o p) + Audit.O11.W o p =
          Audit.O11.S p + Audit.O11.excess p + 1 ∧
        Audit.O11.Dcost p x y +
            Audit.Packing.diff (Audit.O11.eval o p x) (Audit.O11.eval o p y) =
          Audit.O11.changedOut p x y + Audit.Packing.dist (Audit.O11.usesIn o p) x y +
            Audit.O11.GD o p x y
```

### 1015 · [Audit.O11.lower](../MCSPAudit/OWires.lean#L64)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {p : Audit.O11.Prog} {ids P : List Nat}
  {R b : Nat},
  Audit.O11.Good Ω A o p ids P R b →
    ∃ r,
      ids.length + List.length r + Audit.O11.W o p = Audit.O11.S p + Audit.O11.excess p + 1 ∧
        ∀ (x : Audit.Bits),
          x ∈ Ω →
            ∀ (y : Audit.Bits),
              y ∈ Ω →
                Audit.Packing.dist ids x y + Audit.O11.losses p x y ≤
                  Audit.Packing.dist r x y + Audit.O11.GD o p x y +
                    Audit.O11.penalty p ids.length P.length R b
```

### 1016 · [Audit.O11.expansion](../MCSPAudit/OWires.lean#L81)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (s : Audit.Cut.Env),
  ∃ fs,
    fs.length = Audit.O11.W o p ∧
      ∀ (x y : Audit.Bits), Audit.Packing.weighted fs x y = Audit.O11.GD o p (s x) (s y)
```

### 1017 · [Audit.O11.mean](../MCSPAudit/OWires.lean#L104)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {p : Audit.O11.Prog} {ids P : List Nat}
  {R b : Nat},
  Audit.O11.Good Ω A o p ids P R b →
    have k := Audit.O11.penalty p ids.length P.length R b;
    2 * ids.length ≤ Audit.O11.S p + Audit.O11.excess p + 1 + 2 * k ∧
      2 * Audit.Guards.pairSum Ω (Audit.O11.losses p) ≤
        Ω.length * (Ω.length * Audit.O11.tau p ids.length P.length R b)
```

## OXor

[Module](../MCSPAudit/OXor.lean) · 5 named theorems

### 1018 · [Audit.O11.exposed_size](../MCSPAudit/OXor.lean#L14)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (d : Audit.Bits),
  (Audit.O11.exposed o p d).length = 2 * Audit.O11.A p + Audit.O11.arity p + 1
```

### 1019 · [Audit.O11.unchanged](../MCSPAudit/OXor.lean#L27)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (d : Audit.Bits),
  (∀ (b : Bool), b ∈ Audit.O11.exposed o p d → b = false) →
    ∀ (x : Audit.Bits), Audit.O11.eval o p (Audit.Program.add x d) = Audit.O11.eval o p x
```

### 1020 · [Audit.O11.compile11](../MCSPAudit/OXor.lean#L53)

```lean
∀ (ids : Audit.Row),
  List.Nodup ids →
    ∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (pool : Audit.Packing.Signal → Prop),
      (∀ (f : Audit.Packing.Signal), Audit.X7.Base ids f → pool f) →
        (∀ (f : Audit.Packing.Signal), pool f → Audit.X7.Valid ids f) →
          ∀ (s : Nat → Audit.Packing.Signal),
            (∀ (i : Nat), pool (s i)) →
              ∀ (out : Audit.X7.Forms),
                (∀ (f : Audit.Packing.Signal), f ∈ out → pool f) →
                  ∃ fs,
                    Audit.X7.Can (Audit.X7.Heavy ids) pool (Audit.O11.X p) fs ∧
                      (∀ (f : Audit.Packing.Signal), f ∈ fs → Audit.Spec.Test.Linear f) ∧
                        ∀ (x : Audit.Bits),
                          List.map (fun f => f x) fs =
                            List.map (fun f => f x) out ++
                              Audit.O11.exposed o p fun i => s i x
```

### 1021 · [Audit.O11.realize11](../MCSPAudit/OXor.lean#L143)

```lean
∀ (ids : Audit.Row),
  List.Nodup ids →
    ∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (r : Nat),
      (∀ (d : Audit.Bits),
          Audit.X7.Short ids r d →
            ∃ x, Audit.O11.eval o p (Audit.Program.add x d) ≠ Audit.O11.eval o p x) →
        ∃ fs,
          Audit.X7.Can (Audit.X7.Heavy ids) (Audit.X7.Base ids) (Audit.O11.X p) fs ∧
            (∀ (f : Audit.Packing.Signal), f ∈ fs → Audit.Spec.Test.Linear f) ∧
              List.length fs = 2 * Audit.O11.A p + Audit.O11.arity p + 1 ∧
                Audit.X7.Far ids r fs
```

### 1022 · [Audit.O11.xor_bound](../MCSPAudit/OXor.lean#L173)

```lean
∀ {ids : Audit.Row} {r F j : Nat} (o : Audit.Program.Wire) (p : Audit.O11.Prog),
  List.Nodup ids →
    (∀ (d : Audit.Bits),
        Audit.X7.Short ids r d →
          ∃ x, Audit.O11.eval o p (Audit.Program.add x d) ≠ Audit.O11.eval o p x) →
      2 ≤ r →
        2 * j ≤ r →
          List.length ids < F ^ j →
            1 ≤ F →
              Audit.X7.Bound (List.length ids) (Audit.O11.X p)
                (2 * Audit.O11.A p + Audit.O11.arity p + 1) r F
```
