# 15 · One local check per surviving AND

[Catalogue](README.md) · [Guide](../README.md) · [Start in YBound](../MCSPAudit/YBound.lean)

15 modules · 38 theorems · Draft 11+

Isolate one positive input and count the remaining nonlinear checks on its affine slice.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[YBound](#ybound) · [YChain](#ychain) · [YCompile](#ycompile) · [YCorollary](#ycorollary) · [YFlow](#yflow) · [YFrozen](#yfrozen) · [YGain](#ygain) · [YNonlinear](#ynonlinear) · [YPick](#ypick) · [YRandom](#yrandom) · [YRule](#yrule) · [YSound](#ysound) · [YTeach](#yteach) · [YTests](#ytests) · [YTrial](#ytrial)

## YBound

[Module](../MCSPAudit/YBound.lean) · 4 named theorems

### 1139 · [Audit.Anchor.initialized](../MCSPAudit/YBound.lean#L10)

```lean
∀ (ids P : Audit.Row), Audit.Anchor.Ready ids (Audit.Anchor.start ids P) (Audit.X7.Base ids)
```

### 1140 · [Audit.Anchor.counts](../MCSPAudit/YBound.lean#L27)

```lean
∀ (ids P : Audit.Row) (t : Audit.IR.Tap) (p : Audit.O11.Prog) (x : Audit.Bits),
  have w := Audit.Anchor.stats ids P t p x;
  List.length w.rows = List.length P + Audit.IR.width t p + w.B ∧
    w.B ≤ Audit.O11.A p ∧ w.C ≤ Audit.O11.X p
```

### 1141 · [Audit.Anchor.bound](../MCSPAudit/YBound.lean#L34)

```lean
∀ {ids P : Audit.Row} {t : Audit.IR.Tap} {o : Audit.Program.Wire} {p : Audit.O11.Prog}
  {x : Audit.Bits} {r j G : Nat},
  List.Nodup ids →
    Audit.IR.Tracks (Audit.X7.supported ids) t p id [] →
      Audit.X7.supported ids x →
        Audit.Anchor.Separates ids P r o p x →
          2 ≤ r →
            2 * j ≤ r →
              List.length ids < G ^ j →
                1 ≤ G →
                  have w := Audit.Anchor.stats ids P t p x;
                  Audit.X7.Bound (List.length ids) w.C
                    (List.length P + Audit.IR.width t p + w.B + 1) r G
```

### 1142 · [Audit.Anchor.gap](../MCSPAudit/YBound.lean#L62)

```lean
∀ {ids P : Audit.Row} {t : Audit.IR.Tap} {o : Audit.Program.Wire} {p : Audit.O11.Prog}
  {x : Audit.Bits} {r j G V T : Nat},
  List.Nodup ids →
    Audit.IR.Tracks (Audit.X7.supported ids) t p id [] →
      Audit.X7.supported ids x →
        Audit.Anchor.Separates ids P r o p x →
          2 ≤ r →
            2 * j ≤ r →
              List.length ids < G ^ j →
                1 ≤ G →
                  Audit.Comp.Direct (List.length ids) T V r G →
                    have w := Audit.Anchor.stats ids P t p x;
                    4 * (2 * List.length ids + T) + 9 * V <
                      4 * w.C + 9 * (List.length P + Audit.IR.width t p + w.B)
```

## YChain

[Module](../MCSPAudit/YChain.lean) · 5 named theorems

### 1143 · [Audit.Anchor.chain_counts](../MCSPAudit/YChain.lean#L12)

```lean
∀ (k n : Nat),
  Audit.O11.S (Audit.Anchor.chain k n) = n ∧
    Audit.O11.A (Audit.Anchor.chain k n) = n ∧
      Audit.IR.width Audit.Anchor.noneTap (Audit.Anchor.chain k n) = 0
```

### 1144 · [Audit.Anchor.chain_truth](../MCSPAudit/YChain.lean#L21)

```lean
∀ (k n : Nat) (x : Audit.Bits),
  Audit.O11.eval { src := k + n, sign := false } (Audit.Anchor.chain k n) x = true ↔
    ∀ (i : Nat), k ≤ i → i ≤ k + n → x i = true
```

### 1145 · [Audit.Anchor.fresh](../MCSPAudit/YChain.lean#L47)

```lean
∀ {k : Nat} {rows : Audit.X7.Forms},
  (∀ (f : Audit.Packing.Signal), f ∈ rows → ∃ i, i < k ∧ f = Audit.X7.raw i) →
    Audit.Anchor.OpenPair rows (Audit.X7.raw k) (Audit.X7.raw (k + 1))
```

### 1146 · [Audit.Anchor.through](../MCSPAudit/YChain.lean#L59)

```lean
∀ (k n : Nat) (z : Audit.Anchor.State) (x : Audit.Bits),
  (∀ (i : Nat), k ≤ i → i ≤ k + n → x i = true) →
    (∀ (f : Audit.Packing.Signal), f ∈ z.rows → ∃ i, i < k ∧ f = Audit.X7.raw i) →
      (∀ (i : Nat), k ≤ i → i ≤ k + n → z.f i = Audit.X7.raw i) →
        (Audit.Anchor.walk Audit.Anchor.noneTap (Audit.Anchor.chain k n) x z).B = z.B + n
```

### 1147 · [Audit.Anchor.all_survive](../MCSPAudit/YChain.lean#L93)

```lean
∀ (n : Nat),
  have ids := List.range (n + 1);
  have x := fun i => decide (i ≤ n);
  (Audit.Anchor.stats ids [] Audit.Anchor.noneTap (Audit.Anchor.chain 0 n) x).B = n
```

## YCompile

[Module](../MCSPAudit/YCompile.lean) · 2 named theorems

### 1148 · [Audit.Anchor.extend](../MCSPAudit/YCompile.lean#L14)

```lean
∀ {ids : Audit.Row} {pool : Audit.Packing.Signal → Prop} {z : Audit.Anchor.State},
  List.Nodup ids →
    Audit.Anchor.Ready ids z pool →
      ∀ {a b : Audit.Packing.Signal},
        pool a →
          pool b →
            ∀ (k l r : Bool),
              have c := Audit.Anchor.result z.rows k l r a b;
              ∃ next,
                (∀ (f : Audit.Packing.Signal), pool f → next f) ∧
                  next c ∧
                    (∀ (f : Audit.Packing.Signal), next f → Audit.X7.Valid ids f) ∧
                      ∀ (n : Nat) (fs : Audit.X7.Forms),
                        Audit.X7.Can (Audit.X7.Heavy ids) next n fs →
                          Audit.X7.Can (Audit.X7.Heavy ids) pool
                            (Audit.Anchor.charge k z.rows a b + n) fs
```

### 1149 · [Audit.Anchor.compile](../MCSPAudit/YCompile.lean#L49)

```lean
∀ {ids : Audit.Row} {pool : Audit.Packing.Signal → Prop} {z : Audit.Anchor.State},
  List.Nodup ids →
    Audit.Anchor.Ready ids z pool →
      ∀ (o : Audit.Program.Wire) (t : Audit.IR.Tap) (p : Audit.O11.Prog) (x : Audit.Bits),
        have w := Audit.Anchor.walk t p x z;
        ∃ n,
          w.C = z.C + n ∧
            Audit.X7.Can (Audit.X7.Heavy ids) pool n (Audit.Anchor.finish o w) ∧
              ∀ (f : Audit.Packing.Signal),
                f ∈ Audit.Anchor.finish o w → Audit.Spec.Test.Linear f
```

## YCorollary

[Module](../MCSPAudit/YCorollary.lean) · 4 named theorems

### 1150 · [Audit.Anchor.rank_gain](../MCSPAudit/YCorollary.lean#L10)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits} {s b r j G T D ρ M e : Nat},
  List.Nodup ids →
    ids ≠ [] →
      Audit.Sampling.countBound inputs.length s < 2 ^ (b + 1) →
        ∀ (seeds : List Audit.O11.Coin),
          Audit.Sampling.volume (List.length ids) r * e < seeds.length →
            (∀ (y : Audit.Bits),
                Audit.X7.supported ids y →
                  List.countP
                      (fun c => Audit.O11.runCoin c y != Audit.Sampling.mcsp ids inputs s y)
                      seeds ≤
                    e) →
              (∀ (c : Audit.O11.Coin), c ∈ seeds → Audit.O11.S c.snd ≤ M) →
                (∀ (c : Audit.O11.Coin),
                    c ∈ seeds →
                      ∃ L,
                        Audit.IR.AllRank (Audit.X7.supported ids) D L c.snd id ∧
                          L.length ≤ ρ) →
                  (∀ (c : Audit.O11.Coin),
                      c ∈ seeds →
                        ∀ (x : Audit.Bits) (P : Audit.Row),
                          Audit.Anchor.Alone ids inputs s x P →
                            List.length P ≤ b →
                              ∀ (tap : Audit.IR.Tap),
                                Audit.IR.Tracks (Audit.X7.supported ids) tap c.snd id [] →
                                  have w := Audit.Anchor.stats ids P tap c.snd x;
                                  9 * w.B ≤
                                    4 * (Audit.O11.A c.snd + (Audit.O11.X c.snd - w.C))) →
                    2 ≤ r →
                      2 * j ≤ r →
                        List.length ids < G ^ j →
                          1 ≤ G →
                            Audit.Comp.Direct (List.length ids) T (b + D * ρ) r G →
                              2 * List.length ids + T < M
```

### 1151 · [Audit.Anchor.example_32](../MCSPAudit/YCorollary.lean#L41)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits} {e : Nat},
  List.Nodup ids →
    inputs.length = 32 →
      List.length ids = 2 ^ 32 →
        ∀ (seeds : List Audit.O11.Coin),
          (∀ (y : Audit.Bits),
              Audit.X7.supported ids y →
                List.countP
                    (fun c => Audit.O11.runCoin c y != Audit.Sampling.mcsp ids inputs 32 y)
                    seeds ≤
                  e) →
            2 ^ 4112 * e ≤ seeds.length →
              ∃ x P,
                Audit.Anchor.Alone ids inputs 32 x P ∧
                  List.length P ≤ 500 ∧
                    500 *
                        List.countP
                          (fun c => decide (Audit.Anchor.Cheap ids P x (2 ^ 27) (2 ^ 20) c))
                          seeds ≤
                      seeds.length
```

### 1152 · [Audit.Anchor.many](../MCSPAudit/YCorollary.lean#L58)

```lean
∀ {ids P : Audit.Row} {x : Audit.Bits} {t : Audit.IR.Tap} {c : Audit.O11.Coin},
  ¬Audit.Anchor.Cheap ids P x (2 ^ 27) (2 ^ 20) c →
    Audit.IR.Tracks (Audit.X7.supported ids) t c.snd id [] →
      List.length P + Audit.IR.width t c.snd ≤ 2 ^ 20 →
        Audit.O11.S c.snd ≤ 2 * List.length ids + 2 ^ 26 →
          have w := Audit.Anchor.stats ids P t c.snd x;
          53687092 ≤ w.B ∧
            2 ^ 28 + 4 * (Audit.O11.A c.snd + (Audit.O11.X c.snd - w.C)) < 9 * w.B
```

### 1153 · [Audit.Anchor.stronger_example](../MCSPAudit/YCorollary.lean#L69)

```lean
Audit.Anchor.TrialA (2 ^ 256) 0 (2 ^ 40) (2 ^ 29) (2 ^ 28) 512 3 (2 ^ 235) (2 ^ 230) (2 ^ 151)
    (2 ^ 230) (2 ^ 229) (2 ^ 230 + 2 ^ 40) 0 1 8 ∧
  ¬Audit.Comp.Trial (2 ^ 256) 0 (2 ^ 40) (2 ^ 29) (2 ^ 28) 512 3 (2 ^ 235) (2 ^ 230) (2 ^ 151)
      (2 ^ 230) (2 ^ 229) (2 ^ 230) 0 1 8
```

## YFlow

[Module](../MCSPAudit/YFlow.lean) · 2 named theorems

### 1154 · [Audit.Anchor.meter](../MCSPAudit/YFlow.lean#L31)

```lean
∀ (t : Audit.IR.Tap) (p : Audit.O11.Prog) (x : Audit.Bits) (z : Audit.Anchor.State),
  have w := Audit.Anchor.walk t p x z;
  List.length w.rows + z.B = List.length z.rows + Audit.IR.width t p + w.B ∧
    w.B ≤ z.B + Audit.O11.A p ∧ w.C ≤ z.C + Audit.O11.X p
```

### 1155 · [Audit.Anchor.sub](../MCSPAudit/YFlow.lean#L55)

```lean
∀ (t : Audit.IR.Tap) (p : Audit.O11.Prog) (x : Audit.Bits) (z : Audit.Anchor.State),
  z.rows ⊆ (Audit.Anchor.walk t p x z).rows
```

## YFrozen

[Module](../MCSPAudit/YFrozen.lean) · 2 named theorems

### 1156 · [Audit.Anchor.saved](../MCSPAudit/YFrozen.lean#L6)

```lean
∀ {k : Audit.Bits} {z : Audit.Anchor.State},
  Audit.Comp.Marked k z.f →
    ∀ (t : Audit.IR.Tap) (p : Audit.O11.Prog) (x : Audit.Bits),
      have w := Audit.Anchor.walk t p x z;
      w.B + Audit.Comp.saveA p k ≤ z.B + Audit.O11.A p ∧
        w.C + Audit.Comp.saveX p k ≤ z.C + Audit.O11.X p
```

### 1157 · [Audit.Anchor.after_freeze](../MCSPAudit/YFrozen.lean#L44)

```lean
∀ (ids J : Audit.Row) (t : Audit.IR.Tap) (p : Audit.O11.Prog) (x : Audit.Bits),
  have w := Audit.Anchor.stats ids J t p x;
  w.B + Audit.Comp.saveA p Audit.Packing.zero ≤ Audit.O11.A p ∧
    w.C + Audit.Comp.saveX p Audit.Packing.zero ≤ Audit.O11.X p ∧
      9 * Audit.Comp.saveA p Audit.Packing.zero + 4 * Audit.Comp.saveX p Audit.Packing.zero ≤
        Audit.Anchor.creditA ids J t p x
```

## YGain

[Module](../MCSPAudit/YGain.lean) · 1 named theorems

### 1158 · [Audit.Anchor.gainA](../MCSPAudit/YGain.lean#L12)

```lean
∀ {Ω A : List Audit.Bits} {ids P : Audit.Row} {js : List Audit.Spec.Test.Column} {D : Int}
  {o : Audit.Program.Wire} {p : Audit.O11.Prog} {R b B r F j t h u : Nat} {J : Audit.Row}
  {x : Audit.Bits} {tap : Audit.IR.Tap},
  Audit.IR.Tracks (Audit.X7.supported ids) tap p id [] →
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
                  Audit.X7.supported ids x →
                    Audit.Anchor.Separates ids J r o p x →
                      2 ≤ r →
                        2 * j ≤ r →
                          List.length ids < F ^ j →
                            1 ≤ F →
                              Audit.Anchor.TrialA (List.length ids) (List.length P) b R B r F
                                  t h u (Audit.O11.arity p) (Audit.O11.queries p)
                                  (List.length J + Audit.IR.width tap p)
                                  (Audit.Anchor.creditA ids J tap p x) D
                                  (Audit.Spec.mass js) →
                                2 * List.length ids + t < Audit.O11.S p
```

## YNonlinear

[Module](../MCSPAudit/YNonlinear.lean) · 4 named theorems

### 1159 · [Audit.Anchor.opposite](../MCSPAudit/YNonlinear.lean#L10)

```lean
∀ {rows : Audit.X7.Forms} {a b : Audit.Packing.Signal},
  Audit.Anchor.OpenPair rows a b →
    ∃ d e,
      Audit.X7.Silent rows d ∧
        Audit.X7.Silent rows e ∧
          a d ≠ b d ∧ (a d = true → b e = true) ∧ (b d = true → a e = true)
```

### 1160 · [Audit.Anchor.curvature](../MCSPAudit/YNonlinear.lean#L23)

```lean
∀ (l r a b c e : Bool),
  a ≠ b →
    (a = true → e = true) ∧ (b = true → c = true) →
      (Audit.Anchor.delta true l r a b ^^ Audit.Anchor.delta true l r c e) ≠
        Audit.Anchor.delta true l r (a ^^ c) (b ^^ e)
```

### 1161 · [Audit.Anchor.nonlinear_iff](../MCSPAudit/YNonlinear.lean#L29)

```lean
∀ {rows : Audit.X7.Forms} {a b : Audit.Packing.Signal},
  (∀ (f : Audit.Packing.Signal), f ∈ rows → Audit.Spec.Test.Linear f) →
    Audit.Spec.Test.Linear a →
      Audit.Spec.Test.Linear b →
        ∀ (l r : Bool), Audit.Anchor.Nonlinear rows a b l r ↔ Audit.Anchor.OpenPair rows a b
```

### 1162 · [Audit.Anchor.strict_cut](../MCSPAudit/YNonlinear.lean#L56)

```lean
∀ {rows : Audit.X7.Forms} {a b : Audit.Packing.Signal},
  Audit.Anchor.OpenPair rows a b →
    (∀ (d : Audit.Bits), Audit.X7.Silent (rows ++ [a]) d → Audit.X7.Silent rows d) ∧
      ∃ d, Audit.X7.Silent rows d ∧ ¬Audit.X7.Silent (rows ++ [a]) d
```

## YPick

[Module](../MCSPAudit/YPick.lean) · 2 named theorems

### 1163 · [Audit.Anchor.pick](../MCSPAudit/YPick.lean#L11)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits} {s b : Nat},
  List.Nodup ids →
    Audit.Sampling.countBound inputs.length s < 2 ^ (b + 1) →
      ∃ x P, Audit.Anchor.Alone ids inputs s x P ∧ List.length P ≤ b
```

### 1164 · [Audit.Anchor.neighborhood](../MCSPAudit/YPick.lean#L20)

```lean
∀ {ids P : Audit.Row} {inputs : List Audit.Bits} {s r : Nat} {x : Audit.Bits},
  List.Nodup ids →
    ids ≠ [] →
      Audit.Anchor.Alone ids inputs s x P →
        ∃ tests,
          tests.length ≤ Audit.Sampling.volume (List.length ids) r ∧
            (∀ (y : Audit.Bits), y ∈ tests → Audit.X7.supported ids y) ∧
              x ∈ tests ∧
                ∀ (d : Audit.Bits),
                  Audit.X7.Short ids r d →
                    (∀ (i : Nat), i ∈ P → d i = false) →
                      Audit.Program.add x d ∈ tests ∧
                        Audit.Sampling.mcsp ids inputs s (Audit.Program.add x d) ≠
                          Audit.Sampling.mcsp ids inputs s x
```

## YRandom

[Module](../MCSPAudit/YRandom.lean) · 3 named theorems

### 1165 · [Audit.Anchor.separate](../MCSPAudit/YRandom.lean#L15)

```lean
∀ {ids P : Audit.Row} {inputs : List Audit.Bits} {x : Audit.Bits} {s r : Nat}
  {o : Audit.Program.Wire} {p : Audit.O11.Prog} {tests : List Audit.Bits},
  (∀ (d : Audit.Bits),
      Audit.X7.Short ids r d →
        (∀ (i : Nat), i ∈ P → d i = false) →
          Audit.Program.add x d ∈ tests ∧
            Audit.Sampling.mcsp ids inputs s (Audit.Program.add x d) ≠
              Audit.Sampling.mcsp ids inputs s x) →
    x ∈ tests →
      (∀ (y : Audit.Bits),
          y ∈ tests → Audit.O11.eval o p y = Audit.Sampling.mcsp ids inputs s y) →
        Audit.Anchor.Separates ids P r o p x
```

### 1166 · [Audit.Anchor.rare_low](../MCSPAudit/YRandom.lean#L24)

```lean
∀ {ids P : Audit.Row} {inputs : List Audit.Bits} {x : Audit.Bits} {s r j G T V e : Nat},
  List.Nodup ids →
    ids ≠ [] →
      Audit.Anchor.Alone ids inputs s x P →
        ∀ (seeds : List Audit.O11.Coin),
          (∀ (y : Audit.Bits),
              Audit.X7.supported ids y →
                List.countP
                    (fun c => Audit.O11.runCoin c y != Audit.Sampling.mcsp ids inputs s y)
                    seeds ≤
                  e) →
            2 ≤ r →
              2 * j ≤ r →
                List.length ids < G ^ j →
                  1 ≤ G →
                    Audit.Comp.Direct (List.length ids) T V r G →
                      List.countP (fun c => decide (Audit.Anchor.Cheap ids P x T V c)) seeds ≤
                        Audit.Sampling.volume (List.length ids) r * e
```

### 1167 · [Audit.Anchor.survivor](../MCSPAudit/YRandom.lean#L43)

```lean
∀ {ids P : Audit.Row} {x : Audit.Bits} {T V : Nat} {t : Audit.IR.Tap} {c : Audit.O11.Coin},
  ¬Audit.Anchor.Cheap ids P x T V c →
    Audit.IR.Tracks (Audit.X7.supported ids) t c.snd id [] →
      List.length P + Audit.IR.width t c.snd ≤ V →
        have w := Audit.Anchor.stats ids P t c.snd x;
        4 * (2 * List.length ids + T) + 4 * (Audit.O11.X c.snd - w.C) +
              9 * (Audit.O11.A c.snd - w.B) <
            4 * Audit.O11.S c.snd + 5 * Audit.O11.A c.snd ∧
          (9 * w.B ≤ 4 * (Audit.O11.A c.snd + (Audit.O11.X c.snd - w.C)) →
            2 * List.length ids + T < Audit.O11.S c.snd)
```

## YRule

[Module](../MCSPAudit/YRule.lean) · 3 named theorems

### 1168 · [Audit.Anchor.local_rule](../MCSPAudit/YRule.lean#L25)

```lean
∀ {rows : Audit.X7.Forms} {a b : Audit.Packing.Signal} {d : Audit.Bits} (k l r : Bool),
  Audit.X7.Silent rows d →
    Audit.X7.Silent (Audit.Anchor.test rows k a b) d →
      Audit.Anchor.result rows k l r a b d = Audit.Anchor.delta k l r (a d) (b d)
```

### 1169 · [Audit.Anchor.aliases](../MCSPAudit/YRule.lean#L51)

```lean
∀ {rows : Audit.X7.Forms} {k l r : Bool} {a b : Audit.Packing.Signal},
  ¬(k = false ∧ Audit.Anchor.OpenPair rows a b) →
    Audit.Anchor.result rows k l r a b = Audit.X7.blank ∨
      Audit.Anchor.result rows k l r a b = a ∨ Audit.Anchor.result rows k l r a b = b
```

### 1170 · [Audit.Anchor.genuine](../MCSPAudit/YRule.lean#L71)

```lean
∀ {rows : Audit.X7.Forms} {a b : Audit.Packing.Signal},
  Audit.Anchor.OpenPair rows a b → ∃ d, Audit.X7.Silent rows d ∧ a d = true
```

## YSound

[Module](../MCSPAudit/YSound.lean) · 2 named theorems

### 1171 · [Audit.Anchor.next_bin](../MCSPAudit/YSound.lean#L8)

```lean
∀ {t : Audit.IR.Tap} {p : Audit.O11.Prog} {x y d : Audit.Bits} {z : Audit.Anchor.State}
  {g : Audit.Program.Op},
  Audit.Anchor.Matches z x y d →
    Audit.X7.Silent (Audit.Anchor.move t p x z (Audit.O11.Inst.bin g)).rows d →
      Audit.Anchor.Matches (Audit.Anchor.move t p x z (Audit.O11.Inst.bin g))
        (Audit.Program.step g x) (Audit.Program.step g y) d
```

### 1172 · [Audit.Anchor.sound](../MCSPAudit/YSound.lean#L27)

```lean
∀ {U : Audit.IR.Domain} {t : Audit.IR.Tap} {p : Audit.O11.Prog} {s : Audit.Cut.Env}
  {h : List Audit.Packing.Signal} {x y d : Audit.Bits} {z : Audit.Anchor.State},
  Audit.IR.Tracks U t p s h →
    ∀ (o : Audit.Program.Wire),
      U x →
        U y →
          (∀ (f : Audit.Packing.Signal), f ∈ h → f x = f y) →
            Audit.Anchor.Matches z (s x) (s y) d →
              Audit.X7.Silent (Audit.Anchor.finish o (Audit.Anchor.walk t p (s x) z)) d →
                Audit.O11.eval o p (s y) = Audit.O11.eval o p (s x)
```

## YTeach

[Module](../MCSPAudit/YTeach.lean) · 1 named theorems

### 1173 · [Audit.Anchor.teach](../MCSPAudit/YTeach.lean#L7)

```lean
∀ {b : Nat} {L : List Audit.Bits},
  L ≠ [] →
    L.length < 2 ^ (b + 1) →
      ∃ x,
        x ∈ L ∧
          ∃ P,
            List.length P ≤ b ∧
              ∀ (y : Audit.Bits), y ∈ L → (∀ (i : Nat), i ∈ P → x i = y i) → x = y
```

## YTests

[Module](../MCSPAudit/YTests.lean) · 1 named theorems

### 1174 · [Audit.Anchor.on_testsA](../MCSPAudit/YTests.lean#L9)

```lean
∀ {Ω Y tests inputs : List Audit.Bits} {ids : Audit.Row} {js : List Audit.Spec.Test.Column}
  {d R b B r s e t H u F j M0 : Nat},
  Audit.Sampling.Plan ids inputs s R 2 b Y tests →
    Audit.Sampling.Draws Ω ids inputs js s (2 * B + 1) d →
      3 ≤ B →
        ids ≠ [] →
          ∀ (seeds : List Audit.O11.Coin),
            (Audit.Sampling.testBound (List.length ids) inputs.length s R 2 +
                    Audit.Sampling.volume (List.length ids) r) *
                  e <
                seeds.length →
              (∀ (x : Audit.Bits),
                  Audit.X7.supported ids x →
                    List.countP
                        (fun c => Audit.O11.runCoin c x != Audit.Sampling.mcsp ids inputs s x)
                        seeds ≤
                      e) →
                (∀ (c : Audit.O11.Coin), c ∈ seeds → Audit.O11.S c.snd ≤ M0) →
                  (∀ (c : Audit.O11.Coin),
                      c ∈ seeds → Audit.O11.usesIn c.fst (Audit.O11.trimmed c) ⊆ ids) →
                    (∀ (c : Audit.O11.Coin),
                        c ∈ seeds →
                          (∀ (x : Audit.Bits),
                              x ∈ tests →
                                Audit.O11.runCoin c x = Audit.Sampling.mcsp ids inputs s x) →
                            ∀ (x : Audit.Bits),
                              x ∈ Y →
                                ∀ (J : Audit.Row),
                                  List.length J ≤ b →
                                    ∃ tap,
                                      Audit.IR.Tracks (Audit.X7.supported ids) tap
                                          (Audit.O11.trimmed c) id [] ∧
                                        Audit.Anchor.TrialA (List.length ids) 0 b R B r F t H
                                          u (Audit.O11.arity (Audit.O11.trimmed c))
                                          (Audit.O11.queries (Audit.O11.trimmed c))
                                          (List.length J +
                                            Audit.IR.width tap (Audit.O11.trimmed c))
                                          (Audit.Anchor.creditA ids J tap
                                            (Audit.O11.trimmed c) x)
                                          (↑d) (Audit.Spec.mass js)) →
                      2 ≤ R →
                        2 ≤ r →
                          2 * j ≤ r →
                            List.length ids < F ^ j → 1 ≤ F → 2 * List.length ids + t < M0
```

## YTrial

[Module](../MCSPAudit/YTrial.lean) · 2 named theorems

### 1175 · [Audit.Anchor.poolA](../MCSPAudit/YTrial.lean#L12)

```lean
∀ {N S a s r F t k credit s₁ k₁ : Nat} {D C : Int},
  0 < D →
    Audit.X7.Bound N s₁ k₁ r F →
      4 * s₁ + 9 * k₁ + credit ≤ 4 * s + 9 * (a + k + 1) →
        s + a = S →
          D * (7 * ↑a + 16 * ↑N) ≤ 8 * (D * ↑S + C) →
            S ≤ 2 * N + t →
              28 * D * (↑r + 1) * ↑N ≤
                (5 + 4 * ↑F) *
                  ((↑r + 1) * (D * (68 * ↑t + 63 + 63 * ↑k - 7 * ↑credit) + 40 * C) +
                    56 * D * ↑N)
```

### 1176 · [Audit.Anchor.priceA](../MCSPAudit/YTrial.lean#L42)

```lean
∀ (ids J : Audit.Row) (tap : Audit.IR.Tap) (p : Audit.O11.Prog) (x : Audit.Bits),
  have w := Audit.Anchor.stats ids J tap p x;
  4 * w.C + 9 * (List.length J + Audit.IR.width tap p + w.B + 1) +
      Audit.Anchor.creditA ids J tap p x =
    4 * Audit.O11.X p + 9 * (Audit.O11.A p + (List.length J + Audit.IR.width tap p) + 1)
```
