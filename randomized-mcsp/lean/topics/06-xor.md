# 06 · The quantitative XOR argument

[Catalogue](README.md) · [Guide](../README.md) · [Start in AboveTwo](../MCSPAudit/AboveTwo.lean)

20 modules · 77 theorems · Draft 7

Use the column graph and short-period witnesses to force a strict finite size bound.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[AboveTwo](#abovetwo) · [XBalls](#xballs) · [XBias](#xbias) · [XBuild](#xbuild) · [XChecks](#xchecks) · [XDensity](#xdensity) · [XEnd](#xend) · [XGain](#xgain) · [XGeneral](#xgeneral) · [XGraph](#xgraph) · [XMean](#xmean) · [XMoves](#xmoves) · [XorLemma](#xorlemma) · [XProgram](#xprogram) · [XRandom](#xrandom) · [XRaw](#xraw) · [XRows](#xrows) · [XThreshold](#xthreshold) · [XTree](#xtree) · [XWalk](#xwalk)

## AboveTwo

[Module](../MCSPAudit/AboveTwo.lean) · 3 named theorems

### 0479 · [Audit.X7.slack_upper](../MCSPAudit/AboveTwo.lean#L10)

```lean
∀ {R b B j t h u S N P : Nat},
  S ≤ 2 * N + t →
    B * j ≤ S →
      2 * N + t < B * (h + 1) →
        2 * (2 * N + t) * b < (u + 1) * (u + 1) →
          j ≤ h ∧
            Audit.Packing.slack S N (Audit.Packing.lossK S N P R b) ≤
              t + 1 + 2 * Audit.Packing.K N P R b u
```

### 0480 · [Audit.X7.above_two](../MCSPAudit/AboveTwo.lean#L28)

```lean
∀ {Ω A : List Audit.Bits} {ids P : Audit.Row} {js : List Audit.Spec.Test.Column} {D : Int}
  {o : Audit.Program.Wire} {p : List Audit.Program.Op} {R b B r F j t h u : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    Audit.Spec.Test.Data Ω ids js D →
      ids ≠ [] →
        3 ≤ B →
          Audit.Spec.projects Ω ids (2 * B + 1) →
            2 ≤ R →
              (∀ (w : Audit.Repair.Guesses),
                  (∀ (i : Nat), (w i).src ∈ ids) →
                    List.flatMap Audit.Repair.addresses
                        (Audit.Cut.prepared o p (Audit.Repair.advice w) B) ⊆
                      ids) →
                (∀ (v : Audit.Bits),
                    Audit.X7.Short ids r v →
                      ∃ x,
                        Audit.Program.run o p (Audit.Program.add x v) ≠
                          Audit.Program.run o p x) →
                  2 ≤ r →
                    2 * j ≤ r →
                      List.length ids < F ^ j →
                        1 ≤ F →
                          Audit.X7.Threshold (List.length ids) (List.length P) b R B r F t h u
                              D (Audit.Spec.mass js) →
                            2 * List.length ids + t < p.length
```

### 0481 · [Audit.X7.source_above_two](../MCSPAudit/AboveTwo.lean#L51)

```lean
∀ {Ω A : List Audit.Bits} {ids P : Audit.Row} {js : List Audit.Spec.Test.Column} {D : Int}
  {o : Audit.Program.Wire} {R b B r F j t h u : Nat} {c : List Audit.Cut.Binary},
  Audit.Packing.Sample Ω A o (Audit.Repair.core o c) ids P R b →
    Audit.Spec.Test.Data Ω ids js D →
      ids ≠ [] →
        3 ≤ B →
          Audit.Spec.projects Ω ids (2 * B + 1) →
            2 ≤ R →
              (∀ (w : Audit.Repair.Guesses),
                  (∀ (i : Nat), (w i).src ∈ ids) →
                    List.flatMap Audit.Repair.addresses
                        (Audit.Cut.prepared o (Audit.Repair.core o c) (Audit.Repair.advice w)
                          B) ⊆
                      ids) →
                (∀ (v : Audit.Bits),
                    Audit.X7.Short ids r v →
                      ∃ x,
                        Audit.Cut.original o c (Audit.Program.add x v) ≠
                          Audit.Cut.original o c x) →
                  2 ≤ r →
                    2 * j ≤ r →
                      List.length ids < F ^ j →
                        1 ≤ F →
                          Audit.X7.Threshold (List.length ids) (List.length P) b R B r F t h u
                              D (Audit.Spec.mass js) →
                            2 * List.length ids + t < c.length
```

## XBalls

[Module](../MCSPAudit/XBalls.lean) · 6 named theorems

### 0482 · [Audit.X7.flat_size](../MCSPAudit/XBalls.lean#L9)

```lean
∀ {α β : Type} (xs : List α) (f : α → List β) (n : Nat),
  (∀ (x : α), (f x).length = n) → (List.flatMap f xs).length = xs.length * n
```

### 0483 · [Audit.X7.string_size](../MCSPAudit/XBalls.lean#L16)

```lean
∀ (ids : Audit.Row),
  ids ≠ [] → ∀ (r : Nat), List.length (Audit.X7.strings ids r) ≤ (r + 1) * List.length ids ^ r
```

### 0484 · [Audit.X7.string_in](../MCSPAudit/XBalls.lean#L30)

```lean
∀ {ids t : Audit.Row} {r : Nat}, t ⊆ ids → List.length t ≤ r → t ∈ Audit.X7.strings ids r
```

### 0485 · [Audit.X7.mask_in](../MCSPAudit/XBalls.lean#L46)

```lean
∀ {t : Audit.Row}, List.Nodup t → ∀ (i : Nat), Audit.X7.mask t i = true ↔ i ∈ t
```

### 0486 · [Audit.X7.covers](../MCSPAudit/XBalls.lean#L64)

```lean
∀ {ids : Audit.Row},
  List.Nodup ids →
    ∀ {x : Audit.Bits} {r : Nat},
      Audit.X7.supported ids x → Audit.Packing.weight ids x ≤ r → x ∈ Audit.X7.ball ids r
```

### 0487 · [Audit.X7.test_cover](../MCSPAudit/XBalls.lean#L75)

```lean
∀ {ids P : Audit.Row} {A : List Audit.Bits} {truth : Audit.Packing.Signal} {R r : Nat},
  List.Nodup ids →
    ids ≠ [] →
      (∀ (x : Audit.Bits), x ∈ A → truth x = true) →
        (Audit.Packing.ShortLocal A ids P R fun x => truth x = true) →
          (∀ (v : Audit.Bits),
              Audit.X7.Short ids r v → ∃ x, truth (Audit.Program.add x v) ≠ truth x) →
            ∃ tests,
              Audit.X7.Checks A tests truth ids P R r ∧
                tests.length ≤ Audit.X7.budgetTests A.length (List.length ids) R r
```

## XBias

[Module](../MCSPAudit/XBias.lean) · 5 named theorems

### 0488 · [Audit.X7.scale](../MCSPAudit/XBias.lean#L16)

```lean
∀ (i : Nat) (t : Audit.Row), Audit.X7.H (i :: t) = 4 * Audit.X7.H t
```

### 0489 · [Audit.X7.positive](../MCSPAudit/XBias.lean#L19)

```lean
∀ (t : Audit.Row), 0 < Audit.X7.H t
```

### 0490 · [Audit.X7.sample_closed](../MCSPAudit/XBias.lean#L24)

```lean
∀ (t : Audit.Row) (x : Audit.Bits), x ∈ Audit.X7.sample t → Audit.X7.supported t x
```

### 0491 · [Audit.X7.recurrence](../MCSPAudit/XBias.lean#L39)

```lean
∀ (f : Audit.Packing.Signal),
  Audit.Spec.Test.Linear f →
    ∀ (i : Nat) (t : Audit.Row),
      Audit.X7.avg (i :: t) f =
        if f (Audit.Packing.unitMask i) = true then -2 * Audit.X7.avg t f
        else 4 * Audit.X7.avg t f
```

### 0492 · [Audit.X7.classification](../MCSPAudit/XBias.lean#L52)

```lean
∀ (ids : Audit.Row),
  List.Nodup ids →
    ∀ (f : Audit.Packing.Signal),
      Audit.Spec.Test.Linear f →
        Audit.X7.avg ids f = Audit.X7.H ids ∧
            (fun x => f (Audit.Spec.Test.restrictTo ids x)) = Audit.X7.blank ∨
          (2 * Audit.X7.avg ids f = -Audit.X7.H ids ∧
              ∃ i,
                i ∈ ids ∧ (fun x => f (Audit.Spec.Test.restrictTo ids x)) = Audit.X7.raw i) ∨
            -Audit.X7.H ids ≤ 8 * Audit.X7.avg ids f ∧ 4 * Audit.X7.avg ids f ≤ Audit.X7.H ids
```

## XBuild

[Module](../MCSPAudit/XBuild.lean) · 2 named theorems

### 0493 · [Audit.X7.spend_rep](../MCSPAudit/XBuild.lean#L22)

```lean
∀ (j : Nat) (c : Audit.Packing.Signal) (w : Audit.Packing.Signal → Nat),
  Audit.X7.spend (List.replicate j c) w = j * w c
```

### 0494 · [Audit.X7.layout](../MCSPAudit/XBuild.lean#L28)

```lean
∀ {heavy pool : Audit.Packing.Signal → Prop} {s : Nat} {fs : Audit.X7.Forms},
  Audit.X7.Can heavy pool s fs → ∃ M ex, Audit.X7.Layout heavy pool s fs M ex
```

## XChecks

[Module](../MCSPAudit/XChecks.lean) · 3 named theorems

### 0495 · [Audit.X7.Checks7.strict_threshold](../MCSPAudit/XChecks.lean#L5)

```lean
Audit.X7.Threshold (2 ^ 256) 0 (2 ^ 40) (2 ^ 29) (2 ^ 28) 512 3 (2 ^ 231 - 1) (2 ^ 231)
    (2 ^ 150) 1 8 ∧
  2 ^ 256 < 3 ^ 256
```

### 0496 · [Audit.X7.Checks7.short_kernel](../MCSPAudit/XChecks.lean#L13)

```lean
¬Audit.X7.Far [0, 1] 2 [Audit.X7.plus (Audit.X7.raw 0) (Audit.X7.raw 1)]
```

### 0497 · [Audit.X7.Checks7.strict_union](../MCSPAudit/XChecks.lean#L30)

```lean
(∀ (x : Bool), List.countP (fun s => s == x) [false, true] ≤ 1) ∧
  [false, true].length * 1 = [false, true].length ∧
    ¬∃ s, s ∈ [false, true] ∧ ∀ (x : Bool), x ∈ [false, true] → (s == x) = false
```

## XDensity

[Module](../MCSPAudit/XDensity.lean) · 4 named theorems

### 0498 · [Audit.X7.unique_rows](../MCSPAudit/XDensity.lean#L5)

```lean
∀ (vs : Audit.Rows),
  ∃ t, List.Nodup t ∧ List.length t ≤ List.length vs ∧ Audit.load t ≤ Audit.load vs ∧ vs ⊆ t
```

### 0499 · [Audit.X7.columns](../MCSPAudit/XDensity.lean#L17)

```lean
∀ {ids : List Nat} {vs : Audit.Rows} {r : Nat},
  ids.Nodup →
    Audit.X7.Dist ids r vs →
      2 ≤ r →
        (List.map (Audit.Col.column vs) ids).Nodup ∧ ¬[] ∈ List.map (Audit.Col.column vs) ids
```

### 0500 · [Audit.X7.volume3](../MCSPAudit/XDensity.lean#L45)

```lean
∀ (vs : Audit.Rows) (ids : Audit.Row),
  ¬[] ∈ List.map (Audit.Col.column vs) ids →
    3 * List.length ids ≤
      Audit.Col.volume vs ids +
          2 * (List.filter (fun i => List.length (Audit.Col.column vs i) == 1) ids).length +
        (List.filter (fun i => List.length (Audit.Col.column vs i) == 2) ids).length
```

### 0501 · [Audit.X7.density](../MCSPAudit/XDensity.lean#L59)

```lean
∀ {ids : List Nat} {r : Nat} {vs : Audit.Rows} {F : Nat},
  ids.Nodup →
    Audit.X7.Dist ids r vs →
      2 ≤ r →
        ∀ (j : Nat),
          2 * j ≤ r →
            ids.length < F ^ j →
              1 ≤ F → 3 * ids.length ≤ Audit.load vs + (2 + F) * List.length vs
```

## XEnd

[Module](../MCSPAudit/XEnd.lean) · 1 named theorems

### 0502 · [Audit.X7.randomized_gain](../MCSPAudit/XEnd.lean#L10)

```lean
∀ {Ω A : List Audit.Bits} {truth : Audit.Packing.Signal} {ids P : Audit.Row}
  {js : List Audit.Spec.Test.Column} {D : Int} {o : Audit.Program.Wire}
  {R b B r F j q h u m S : Nat} {C Sq : Audit.Spec.Test.Word → Prop}
  {inputs : List Audit.Bits} {rest : Audit.X7.Forms} (seeds : List (List Audit.Cut.Binary)),
  (∀ (c : List Audit.Cut.Binary), c ∈ seeds → c.length ≤ S) →
    (∀ (x : Audit.Bits),
        List.countP (fun c => Audit.Cut.original o c x != truth x) seeds ≤ m) →
      Audit.X7.budgetTests A.length (List.length ids) R r * m < seeds.length →
        List.Nodup ids →
          ids ≠ [] →
            Ω ⊆ A →
              A.length < 2 ^ (b + 1) →
                (∀ (x : Audit.Bits),
                    x ∈ Ω → ∀ (y : Audit.Bits), y ∈ Ω → ∀ (i : Nat), x i ≠ y i → i ∈ ids) →
                  (∀ (x : Audit.Bits), x ∈ A → truth x = true) →
                    (Audit.Packing.ShortLocal A ids P R fun x => truth x = true) →
                      (∀ (v : Audit.Bits),
                          Audit.X7.Short ids r v →
                            ∃ x, truth (Audit.Program.add x v) ≠ truth x) →
                        Audit.Spec.Test.SquareCode ids js D C Sq →
                          Audit.Spec.Test.Generator Ω ids js inputs →
                            Audit.Guards.Uniform Ω →
                              (∀ (a : Audit.Spec.Test.Column),
                                  a ∈ js →
                                    ∀ (z : Audit.Spec.Test.Triple × Audit.Spec.Test.Triple),
                                      z ∈ Audit.Spec.Test.draws →
                                        ∃ x, x ∈ Ω ∧ Audit.Spec.Test.move ids a z x ∈ Ω) →
                                0 < D →
                                  D ≤ Audit.Spec.mass js →
                                    Audit.Spec.Table Ω (Audit.Spec.basis ids rest) →
                                      (∀ (f : Audit.Packing.Signal),
                                          f ∈ rest → Audit.Spec.Test.Linear f) →
                                        3 ≤ B →
                                          Audit.Spec.projects Ω ids (2 * B + 1) →
                                            2 ≤ R →
                                              (∀ (c : List Audit.Cut.Binary),
                                                  c ∈ seeds →
                                                    ∀ (w : Audit.Repair.Guesses),
                                                      (∀ (i : Nat), (w i).src ∈ ids) →
                                                        List.flatMap Audit.Repair.addresses
                                                            (Audit.Cut.prepared o
                                                              (Audit.Repair.core o c)
                                                              (Audit.Repair.advice w) B) ⊆
                                                          ids) →
                                                2 ≤ r →
                                                  2 * j ≤ r →
                                                    List.length ids < F ^ j →
                                                      1 ≤ F →
                                                        2 * List.length ids + q ≤
                                                            B * (h + 1) →
                                                          2 * (2 * List.length ids + q) * b <
                                                              (u + 1) * (u + 1) →
                                                            List.length P + b + 1 ≤ q →
                                                              h ≤ q →
                                                                Audit.Packing.K
                                                                      (List.length ids)
                                                                      (List.length P) R b u ≤
                                                                    q →
                                                                  4 * (5 + 4 * F) ≤ r + 1 →
                                                                    160000 * (5 + 4 * ↑F) *
                                                                            Audit.Spec.mass
                                                                              js *
                                                                          ↑q ≤
                                                                        D *
                                                                          ↑(List.length ids) →
                                                                      2 * List.length ids +
                                                                          q ≤
                                                                        S
```

## XGain

[Module](../MCSPAudit/XGain.lean) · 4 named theorems

### 0503 · [Audit.X7.budget](../MCSPAudit/XGain.lean#L7)

```lean
∀ (D L : Int),
  0 < D →
    D ≤ L →
      ∀ (P b h T t : Nat),
        P + (b + 1) ≤ t + 1 →
          h ≤ t + 1 →
            T ≤ 3 * (t + 1) →
              D * (20 * ↑t + 9) + 16 * Audit.X7.cost D L P (b + 1) h T ≤ 299636 * L * (↑t + 1)
```

### 0504 · [Audit.X7.margin](../MCSPAudit/XGain.lean#L20)

```lean
∀ (Y W D L N q fee : Int),
  0 < Y →
    0 < D →
      0 < N →
        4 * Y ≤ W →
          160000 * Y * L * q ≤ D * N →
            fee ≤ 299636 * L * q → Y * (W * fee + 8 * D * N) < 4 * D * W * N
```

### 0505 · [Audit.X7.sufficient](../MCSPAudit/XGain.lean#L34)

```lean
∀ {N P b R B r F t h u : Nat} {D L : Int},
  0 < N →
    0 < D →
      D ≤ L →
        2 * N + t < B * (h + 1) →
          2 * (2 * N + t) * b < (u + 1) * (u + 1) →
            P + (b + 1) ≤ t + 1 →
              h ≤ t + 1 →
                Audit.Packing.K N P R b u ≤ t + 1 →
                  4 * (5 + 4 * F) ≤ r + 1 →
                    160000 * (5 + 4 * ↑F) * L * (↑t + 1) ≤ D * ↑N →
                      Audit.X7.Threshold N P b R B r F t h u D L
```

### 0506 · [Audit.X7.additive_gain](../MCSPAudit/XGain.lean#L45)

```lean
∀ {Ω A : List Audit.Bits} {ids P : Audit.Row} {js : List Audit.Spec.Test.Column} {D : Int}
  {o : Audit.Program.Wire} {p : List Audit.Program.Op} {R b B r F j q h u : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    Audit.Spec.Test.Data Ω ids js D →
      ids ≠ [] →
        3 ≤ B →
          Audit.Spec.projects Ω ids (2 * B + 1) →
            2 ≤ R →
              (∀ (w : Audit.Repair.Guesses),
                  (∀ (i : Nat), (w i).src ∈ ids) →
                    List.flatMap Audit.Repair.addresses
                        (Audit.Cut.prepared o p (Audit.Repair.advice w) B) ⊆
                      ids) →
                (∀ (v : Audit.Bits),
                    Audit.X7.Short ids r v →
                      ∃ x,
                        Audit.Program.run o p (Audit.Program.add x v) ≠
                          Audit.Program.run o p x) →
                  2 ≤ r →
                    2 * j ≤ r →
                      List.length ids < F ^ j →
                        1 ≤ F →
                          2 * List.length ids + q ≤ B * (h + 1) →
                            2 * (2 * List.length ids + q) * b < (u + 1) * (u + 1) →
                              List.length P + b + 1 ≤ q →
                                h ≤ q →
                                  Audit.Packing.K (List.length ids) (List.length P) R b u ≤
                                      q →
                                    4 * (5 + 4 * F) ≤ r + 1 →
                                      160000 * (5 + 4 * ↑F) * Audit.Spec.mass js * ↑q ≤
                                          D * ↑(List.length ids) →
                                        2 * List.length ids + q ≤ p.length
```

## XGeneral

[Module](../MCSPAudit/XGeneral.lean) · 3 named theorems

### 0507 · [Audit.X7.normalize](../MCSPAudit/XGeneral.lean#L12)

```lean
∀ {ids : Audit.Row},
  List.Nodup ids →
    ∀ {pool : Audit.Packing.Signal → Prop} {s : Nat} {fs : Audit.X7.Forms},
      (∀ (f : Audit.Packing.Signal), Audit.X7.Base ids f → pool f) →
        (∀ (f : Audit.Packing.Signal), pool f → Audit.X7.Valid ids f) →
          Audit.X7.Can (fun x => True) pool s fs →
            Audit.X7.Can (Audit.X7.Heavy ids) pool s fs ∧
              ∀ (f : Audit.Packing.Signal), f ∈ fs → Audit.Spec.Test.Linear f
```

### 0508 · [Audit.X7.arbitrary_xor](../MCSPAudit/XGeneral.lean#L39)

```lean
∀ {ids : Audit.Row} {fs : Audit.X7.Forms} {s r F j : Nat},
  List.Nodup ids →
    Audit.X7.Circuit ids s fs →
      Audit.X7.Far ids r fs →
        2 ≤ r →
          2 * j ≤ r →
            List.length ids < F ^ j →
              1 ≤ F → Audit.X7.Bound (List.length ids) s (List.length fs) r F
```

### 0509 · [Audit.X7.choose_factor](../MCSPAudit/XGeneral.lean#L48)

```lean
∀ (N j : Nat), 1 ≤ j → ∃ F, 1 ≤ F ∧ N < F ^ j ∧ (F - 1) ^ j ≤ N
```

## XGraph

[Module](../MCSPAudit/XGraph.lean) · 2 named theorems

### 0510 · [Audit.X7.peel](../MCSPAudit/XGraph.lean#L6)

```lean
∀ {ids : Audit.Row} {vs core : Audit.Rows} {F : Nat},
  core ⊆ vs →
    ∀ (es : Audit.Row),
      List.Nodup es →
        (∀ (i : Nat), i ∈ es → ∃ a, a ∈ core ∧ ∃ b, b ∈ core ∧ Audit.X7.Edge ids vs a b i) →
          F * List.length core < List.length es →
            ∃ sub, List.length sub ≤ List.length core ∧ sub ≠ [] ∧ Audit.X7.Thick ids vs sub F
```

### 0511 · [Audit.X7.graph_bound](../MCSPAudit/XGraph.lean#L52)

```lean
∀ {ids : Audit.Row} {vs : Audit.Rows} {r F : Nat},
  List.Nodup ids →
    Audit.X7.Dist ids r vs →
      List.Nodup vs →
        ∀ (j : Nat),
          2 * j ≤ r →
            List.length ids < F ^ j →
              1 ≤ F →
                (List.filter (fun i => List.length (Audit.Col.column vs i) == 2) ids).length ≤
                  F * List.length vs
```

## XMean

[Module](../MCSPAudit/XMean.lean) · 7 named theorems

### 0512 · [Audit.X7.avg_raw](../MCSPAudit/XMean.lean#L7)

```lean
∀ {ids : Audit.Row},
  List.Nodup ids →
    ∀ {i : Nat}, i ∈ ids → 2 * Audit.X7.avg ids (Audit.X7.raw i) = -Audit.X7.H ids
```

### 0513 · [Audit.X7.base_linear](../MCSPAudit/XMean.lean#L29)

```lean
∀ {ids : Audit.Row} {f : Audit.Packing.Signal},
  Audit.X7.Base ids f → Audit.Spec.Test.Linear f ∧ Audit.X7.Local ids f
```

### 0514 · [Audit.X7.lin_avg](../MCSPAudit/XMean.lean#L34)

```lean
∀ {ids : Audit.Row},
  List.Nodup ids →
    ∀ {f : Audit.Packing.Signal},
      Audit.Spec.Test.Linear f → -Audit.X7.H ids ≤ 2 * Audit.X7.avg ids f
```

### 0515 · [Audit.X7.mean_cons](../MCSPAudit/XMean.lean#L40)

```lean
∀ (ids : Audit.Row) (f : Audit.Packing.Signal) (fs : Audit.X7.Forms),
  2 * Audit.X7.mean ids (f :: fs) =
    Audit.X7.H ids - Audit.X7.avg ids f + 2 * Audit.X7.mean ids fs
```

### 0516 · [Audit.X7.mean_up](../MCSPAudit/XMean.lean#L48)

```lean
∀ (ids : Audit.Row) (fs : Audit.X7.Forms) (d : Int),
  (∀ (f : Audit.Packing.Signal),
      f ∈ fs → 8 * (Audit.X7.H ids - Audit.X7.avg ids f) ≤ d * Audit.X7.H ids) →
    16 * Audit.X7.mean ids fs ≤ d * Audit.X7.H ids * Audit.Spec.mass fs
```

### 0517 · [Audit.X7.mean_raw](../MCSPAudit/XMean.lean#L60)

```lean
∀ (ids : Audit.Row),
  List.Nodup ids →
    (4 * Audit.Spec.sm (Audit.X7.sample ids) fun x => ↑(Audit.Packing.weight ids x)) =
      3 * Audit.X7.H ids * Audit.Spec.mass ids
```

### 0518 · [Audit.X7.branch](../MCSPAudit/XMean.lean#L77)

```lean
∀ {ids : Audit.Row} {fs ex : Audit.X7.Forms} {M : Audit.X7.Matrix} {s r : Nat},
  Audit.X7.Layout (Audit.X7.Heavy ids) (Audit.X7.Base ids) s fs M ex →
    List.Nodup ids →
      Audit.X7.Far ids r fs →
        (∀ (f : Audit.Packing.Signal), f ∈ fs → Audit.Spec.Test.Linear f) →
          (↑r + 1) * Audit.Spec.mass ex ≤
            4 * ((↑r + 1) * (↑s - 2 * Audit.Spec.mass ids)) +
                8 * ((↑r + 1) * Audit.Spec.mass fs) +
              8 * Audit.Spec.mass ids
```

## XMoves

[Module](../MCSPAudit/XMoves.lean) · 3 named theorems

### 0519 · [Audit.X7.pair_le](../MCSPAudit/XMoves.lean#L21)

```lean
∀ (d e : Audit.Bits) (ts : List Audit.Bits) (f : Audit.Packing.Signal),
  Audit.Spec.Test.Linear f →
    List.countP f (Audit.Program.add d e :: ts) ≤ List.countP f (d :: e :: ts)
```

### 0520 · [Audit.X7.act_cons](../MCSPAudit/XMoves.lean#L26)

```lean
∀ (f : Audit.Packing.Signal) (fs : Audit.X7.Forms) (x : Audit.Bits),
  Audit.X7.act (f :: fs) x = (f x).toNat + Audit.X7.act fs x
```

### 0521 · [Audit.X7.charge](../MCSPAudit/XMoves.lean#L30)

```lean
∀ {ids : Audit.Row} {x : Audit.Bits} {ms : List Audit.Bits},
  Audit.X7.Moves ids x ms →
    ∀ {a b : Audit.Packing.Signal},
      Audit.X7.fits ms x a →
        Audit.X7.fits ms x b →
          ∃ ns,
            Audit.X7.Moves ids x ns ∧
              (∀ (f : Audit.Packing.Signal), Audit.X7.fits ms x f → Audit.X7.fits ns x f) ∧
                Audit.X7.fits ns x (Audit.X7.plus a b) ∧
                  2 * ms.length + (Audit.X7.plus a b x).toNat ≤
                    2 * ns.length + (a x).toNat + (b x).toNat
```

## XorLemma

[Module](../MCSPAudit/XorLemma.lean) · 3 named theorems

### 0522 · [Audit.X7.arithmetic](../MCSPAudit/XorLemma.lean#L13)

```lean
∀ (N s k J R F : Int),
  0 ≤ N →
    0 ≤ k →
      0 ≤ R →
        0 ≤ F →
          R * J ≤ 4 * (R * (s - 2 * N)) + 8 * (R * k) + 8 * N →
            3 * N ≤ s + (3 + F) * k + (1 + F) * J →
              8 * R * N * (5 + 4 * F) + 4 * R * N ≤
                (5 + 4 * F) * (R * (4 * s + 9 * k) + 8 * N)
```

### 0523 · [Audit.X7.xor_lemma](../MCSPAudit/XorLemma.lean#L25)

```lean
∀ {ids : Audit.Row} {fs : Audit.X7.Forms} {s r F j : Nat},
  List.Nodup ids →
    Audit.X7.Can (Audit.X7.Heavy ids) (Audit.X7.Base ids) s fs →
      (∀ (f : Audit.Packing.Signal), f ∈ fs → Audit.Spec.Test.Linear f) →
        Audit.X7.Far ids r fs →
          2 ≤ r →
            2 * j ≤ r →
              List.length ids < F ^ j →
                1 ≤ F → Audit.X7.Bound (List.length ids) s (List.length fs) r F
```

### 0524 · [Audit.X7.program_bound](../MCSPAudit/XorLemma.lean#L38)

```lean
∀ {ids : Audit.Row} {r F j : Nat} (o : Audit.Program.Wire) (p : List Audit.Program.Op),
  List.Nodup ids →
    (∀ (d : Audit.Bits),
        Audit.X7.Short ids r d →
          ∃ x, Audit.Program.run o p (Audit.Program.add x d) ≠ Audit.Program.run o p x) →
      2 ≤ r →
        2 * j ≤ r →
          List.length ids < F ^ j →
            1 ≤ F →
              Audit.X7.Bound (List.length ids) (Audit.Program.xors p)
                (2 * Audit.Program.ands p + 1) r F
```

## XProgram

[Module](../MCSPAudit/XProgram.lean) · 3 named theorems

### 0525 · [Audit.X7.extend_valid](../MCSPAudit/XProgram.lean#L6)

```lean
∀ {ids : Audit.Row} {a b : Audit.Packing.Signal},
  Audit.X7.Valid ids a → Audit.X7.Valid ids b → Audit.X7.Valid ids (Audit.X7.plus a b)
```

### 0526 · [Audit.X7.compile](../MCSPAudit/XProgram.lean#L14)

```lean
∀ (ids : Audit.Row),
  List.Nodup ids →
    ∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op)
      (pool : Audit.Packing.Signal → Prop),
      (∀ (f : Audit.Packing.Signal), Audit.X7.Base ids f → pool f) →
        (∀ (f : Audit.Packing.Signal), pool f → Audit.X7.Valid ids f) →
          ∀ (s : Nat → Audit.Packing.Signal),
            (∀ (i : Nat), pool (s i)) →
              ∀ (out : Audit.X7.Forms),
                (∀ (f : Audit.Packing.Signal), f ∈ out → pool f) →
                  ∃ fs,
                    Audit.X7.Can (Audit.X7.Heavy ids) pool (Audit.Program.xors p) fs ∧
                      (∀ (f : Audit.Packing.Signal), f ∈ fs → Audit.Spec.Test.Linear f) ∧
                        ∀ (x : Audit.Bits),
                          List.map (fun f => f x) fs =
                            List.map (fun f => f x) out ++
                              Audit.Program.ports o p fun i => s i x
```

### 0527 · [Audit.X7.realize](../MCSPAudit/XProgram.lean#L85)

```lean
∀ (ids : Audit.Row),
  List.Nodup ids →
    ∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (r : Nat),
      (∀ (d : Audit.Bits),
          Audit.X7.Short ids r d →
            ∃ x, Audit.Program.run o p (Audit.Program.add x d) ≠ Audit.Program.run o p x) →
        ∃ fs,
          Audit.X7.Can (Audit.X7.Heavy ids) (Audit.X7.Base ids) (Audit.Program.xors p) fs ∧
            (∀ (f : Audit.Packing.Signal), f ∈ fs → Audit.Spec.Test.Linear f) ∧
              List.length fs = 2 * Audit.Program.ands p + 1 ∧ Audit.X7.Far ids r fs
```

## XRandom

[Module](../MCSPAudit/XRandom.lean) · 3 named theorems

### 0528 · [Audit.X7.choose_seed](../MCSPAudit/XRandom.lean#L8)

```lean
∀ {α β : Type} (seeds : List α) (tests : List β) (bad : α → β → Bool) (m : Nat),
  tests.length * m < seeds.length →
    (∀ (x : β), x ∈ tests → List.countP (fun s => bad s x) seeds ≤ m) →
      ∃ c, c ∈ seeds ∧ ∀ (x : β), x ∈ tests → bad c x = false
```

### 0529 · [Audit.X7.single_short](../MCSPAudit/XRandom.lean#L42)

```lean
∀ {ids : Audit.Row},
  List.Nodup ids →
    ∀ {i : Nat},
      i ∈ ids → ∀ {r : Nat}, 2 ≤ r → Audit.X7.Short ids r (Audit.Packing.unitMask i)
```

### 0530 · [Audit.X7.finite_randomized](../MCSPAudit/XRandom.lean#L51)

```lean
∀ {Ω A tests : List Audit.Bits} {truth : Audit.Packing.Signal} {ids P : Audit.Row}
  {js : List Audit.Spec.Test.Column} {D : Int} {o : Audit.Program.Wire}
  {R b B r F j t h u m S : Nat} (seeds : List (List Audit.Cut.Binary)),
  (∀ (c : List Audit.Cut.Binary), c ∈ seeds → c.length ≤ S) →
    (∀ (x : Audit.Bits),
        x ∈ tests → List.countP (fun c => Audit.Cut.original o c x != truth x) seeds ≤ m) →
      tests.length * m < seeds.length →
        Audit.X7.Checks A tests truth ids P R r →
          List.Nodup ids →
            ids ≠ [] →
              Ω ⊆ A →
                A.length < 2 ^ (b + 1) →
                  (∀ (x : Audit.Bits),
                      x ∈ Ω → ∀ (y : Audit.Bits), y ∈ Ω → ∀ (i : Nat), x i ≠ y i → i ∈ ids) →
                    Audit.Spec.Test.Data Ω ids js D →
                      3 ≤ B →
                        Audit.Spec.projects Ω ids (2 * B + 1) →
                          2 ≤ R →
                            (∀ (c : List Audit.Cut.Binary),
                                c ∈ seeds →
                                  ∀ (w : Audit.Repair.Guesses),
                                    (∀ (i : Nat), (w i).src ∈ ids) →
                                      List.flatMap Audit.Repair.addresses
                                          (Audit.Cut.prepared o (Audit.Repair.core o c)
                                            (Audit.Repair.advice w) B) ⊆
                                        ids) →
                              2 ≤ r →
                                2 * j ≤ r →
                                  List.length ids < F ^ j →
                                    1 ≤ F →
                                      Audit.X7.Threshold (List.length ids) (List.length P) b R
                                          B r F t h u D (Audit.Spec.mass js) →
                                        2 * List.length ids + t < S
```

## XRaw

[Module](../MCSPAudit/XRaw.lean) · 4 named theorems

### 0531 · [Audit.X7.raw_rows](../MCSPAudit/XRaw.lean#L4)

```lean
∀ {ids : Audit.Row} (M : Audit.X7.Matrix),
  (∀ (f : Audit.Packing.Signal), f ∈ List.flatten M → Audit.X7.Base ids f) →
    ∃ vs,
      List.length vs = List.length M ∧
        Audit.load vs ≤ (List.flatten M).length ∧
          ∀ (x : Audit.Bits),
            (∀ (v : Audit.Row), v ∈ vs → Audit.parity x v = false) → Audit.X7.Null M x
```

### 0532 · [Audit.X7.raw_density](../MCSPAudit/XRaw.lean#L29)

```lean
∀ {ids : Audit.Row} {fs ex : Audit.X7.Forms} {M : Audit.X7.Matrix} {s r : Nat},
  Audit.X7.Layout (Audit.X7.Heavy ids) (Audit.X7.Base ids) s fs M ex →
    List.Nodup ids →
      Audit.X7.Far ids r fs →
        2 ≤ r →
          ∀ {F j : Nat},
            2 * j ≤ r →
              List.length ids < F ^ j →
                1 ≤ F →
                  3 * List.length ids ≤
                    s + (3 + F) * List.length fs + (1 + F) * List.length ex
```

### 0533 · [Audit.X7.input_moves](../MCSPAudit/XRaw.lean#L46)

```lean
∀ {ids : Audit.Row},
  List.Nodup ids →
    ∀ (x : Audit.Bits), ∃ ms, Audit.X7.Moves ids x ms ∧ ms.length = Audit.Packing.weight ids x
```

### 0534 · [Audit.X7.point](../MCSPAudit/XRaw.lean#L67)

```lean
∀ {ids : Audit.Row} {fs ex : Audit.X7.Forms} {M : Audit.X7.Matrix} {s r : Nat},
  Audit.X7.Layout (Audit.X7.Heavy ids) (Audit.X7.Base ids) s fs M ex →
    List.Nodup ids →
      Audit.X7.Far ids r fs →
        ∀ (x : Audit.Bits),
          Audit.X7.supported ids x →
            2 * Audit.Packing.weight ids x * (r + 1) ≤
              2 * Audit.Packing.weight ids x +
                (Audit.X7.act (List.flatten M) x + Audit.X7.act ex x + Audit.X7.act fs x) *
                  (r + 1)
```

## XRows

[Module](../MCSPAudit/XRows.lean) · 8 named theorems

### 0535 · [Audit.X7.spend_app](../MCSPAudit/XRows.lean#L10)

```lean
∀ {α : Type} (l r : List α) (w : α → Nat),
  Audit.X7.spend (l ++ r) w = Audit.X7.spend l w + Audit.X7.spend r w
```

### 0536 · [Audit.X7.spend_cons](../MCSPAudit/XRows.lean#L12)

```lean
∀ {α : Type} (a : α) (l : List α) (w : α → Nat),
  Audit.X7.spend (a :: l) w = w a + Audit.X7.spend l w
```

### 0537 · [Audit.X7.spend_one](../MCSPAudit/XRows.lean#L14)

```lean
∀ {α : Type} (l : List α), (Audit.X7.spend l fun x => 1) = l.length
```

### 0538 · [Audit.X7.spend_act](../MCSPAudit/XRows.lean#L16)

```lean
∀ (l : Audit.X7.Forms) (x : Audit.Bits),
  (Audit.X7.spend l fun f => (f x).toNat) = Audit.X7.act l x
```

### 0539 · [Audit.X7.val_app](../MCSPAudit/XRows.lean#L24)

```lean
∀ (x : Audit.Bits) (s t : Audit.X7.Forms),
  Audit.X7.val x (s ++ t) = (Audit.X7.val x s ^^ Audit.X7.val x t)
```

### 0540 · [Audit.X7.val_replace](../MCSPAudit/XRows.lean#L26)

```lean
∀ (c : Audit.Packing.Signal) (u t : Audit.X7.Forms) (x : Audit.Bits),
  Audit.X7.val x u = c x → Audit.X7.val x (Audit.X7.replace c u t) = Audit.X7.val x t
```

### 0541 · [Audit.X7.spent](../MCSPAudit/XRows.lean#L33)

```lean
∀ (M : Audit.X7.Matrix) (c : Audit.Packing.Signal) (u : Audit.X7.Forms)
  (w : Audit.Packing.Signal → Nat),
  Audit.X7.spend (List.map (Audit.X7.replace c u) M).flatten w +
      List.count c (List.flatten M) * w c =
    Audit.X7.spend (List.flatten M) w + List.count c (List.flatten M) * Audit.X7.spend u w
```

### 0542 · [Audit.X7.redo](../MCSPAudit/XRows.lean#L61)

```lean
∀ (M : Audit.X7.Matrix) (a b : Audit.Packing.Signal),
  Audit.X7.plus a b ∈ List.flatten M → ∃ T j, Audit.X7.Redo M T (Audit.X7.plus a b) a b j
```

## XThreshold

[Module](../MCSPAudit/XThreshold.lean) · 3 named theorems

### 0543 · [Audit.X7.cost_mono](../MCSPAudit/XThreshold.lean#L20)

```lean
∀ {D L : Int},
  0 ≤ D →
    0 ≤ L →
      ∀ {P b c h k t w : Nat},
        b ≤ c → h ≤ k → t ≤ w → Audit.X7.cost D L P b h t ≤ Audit.X7.cost D L P c k w
```

### 0544 · [Audit.X7.joint](../MCSPAudit/XThreshold.lean#L27)

```lean
∀ {N S a s r F t : Nat} {D C : Int},
  0 < D →
    Audit.X7.Bound N s (2 * a + 1) r F →
      s + a = S →
        D * (7 * ↑a + 16 * ↑N) ≤ 8 * (D * ↑S + C) →
          S ≤ 2 * N + t →
            4 * D * (↑r + 1) * ↑N ≤
              (5 + 4 * ↑F) * ((↑r + 1) * (D * (20 * ↑t + 9) + 16 * C) + 8 * D * ↑N)
```

### 0545 · [Audit.X7.and_count](../MCSPAudit/XThreshold.lean#L45)

```lean
∀ {Ω A : List Audit.Bits} {ids P : Audit.Row} {js : List Audit.Spec.Test.Column} {D : Int}
  {o : Audit.Program.Wire} {p : List Audit.Program.Op} {R b B : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    Audit.Spec.Test.Data Ω ids js D →
      ids ≠ [] →
        3 ≤ B →
          Audit.Spec.projects Ω ids (2 * B + 1) →
            2 ≤ R →
              (∀ (w : Audit.Repair.Guesses),
                  (∀ (j : Nat), (w j).src ∈ ids) →
                    List.flatMap Audit.Repair.addresses
                        (Audit.Cut.prepared o p (Audit.Repair.advice w) B) ⊆
                      ids) →
                have k := Audit.Packing.lossK p.length (List.length ids) (List.length P) R b;
                have τ := Audit.Packing.slack p.length (List.length ids) k;
                ∃ h,
                  B * h ≤ p.length ∧
                    D * (7 * ↑(Audit.Program.ands p) + 16 * ↑(List.length ids)) ≤
                      8 *
                        (D * ↑p.length +
                          Audit.X7.cost D (Audit.Spec.mass js) (List.length P)
                            (Audit.Packing.columnBits A.length b) h τ)
```

## XTree

[Module](../MCSPAudit/XTree.lean) · 2 named theorems

### 0546 · [Audit.X7.split_paths](../MCSPAudit/XTree.lean#L6)

```lean
∀ {ids : Audit.Row} {vs : Audit.Rows} {r : Nat},
  List.Nodup ids →
    Audit.X7.Dist ids r vs →
      ∀ {a b c z : Audit.Row} {i k : Nat} {s t : Audit.Row},
        Audit.X7.Edge ids vs a b i →
          Audit.X7.Edge ids vs a c k →
            Audit.X7.Walk ids vs b z s →
              Audit.X7.Walk ids vs c z t →
                List.head? s ≠ some i →
                  List.head? t ≠ some k → List.length s + List.length t + 2 ≤ r → i = k
```

### 0547 · [Audit.X7.grow](../MCSPAudit/XTree.lean#L35)

```lean
∀ {ids : Audit.Row} {vs core : Audit.Rows} {r F : Nat},
  List.Nodup ids →
    Audit.X7.Dist ids r vs →
      Audit.X7.Thick ids vs core F →
        ∀ (j : Nat),
          2 * j ≤ r →
            ∀ (a : Audit.Row),
              a ∈ core →
                ∀ (ban : Nat),
                  ∃ ends,
                    List.Nodup ends ∧
                      ends ⊆ core ∧
                        F ^ j ≤ List.length ends ∧
                          ∀ (z : Audit.Row),
                            z ∈ ends →
                              ∃ t,
                                Audit.X7.Walk ids vs a z t ∧
                                  List.length t = j ∧ List.head? t ≠ some ban
```

## XWalk

[Module](../MCSPAudit/XWalk.lean) · 8 named theorems

### 0548 · [Audit.X7.transpose](../MCSPAudit/XWalk.lean#L8)

```lean
∀ (es v : Audit.Row), Audit.parity (Audit.X7.mask es) v = Audit.parity (Audit.X7.mask v) es
```

### 0549 · [Audit.X7.small_mask](../MCSPAudit/XWalk.lean#L21)

```lean
∀ (ids es : Audit.Row),
  List.Nodup ids → Audit.Packing.weight ids (Audit.X7.mask es) ≤ List.length es
```

### 0550 · [Audit.X7.force_zero](../MCSPAudit/XWalk.lean#L25)

```lean
∀ {ids : List Nat} {r : Nat} {vs : Audit.Rows},
  ids.Nodup →
    Audit.X7.Dist ids r vs →
      ∀ {es : Audit.Row},
        es ⊆ ids →
          List.length es ≤ r →
            (∀ (v : Audit.Row), v ∈ vs → Audit.parity (Audit.X7.mask v) es = false) →
              ∀ (i : Nat), Audit.X7.mask es i = false
```

### 0551 · [Audit.X7.Edge.start](../MCSPAudit/XWalk.lean#L47)

```lean
∀ {ids : Audit.Row} {vs : Audit.Rows} {a b : Audit.Row} {i : Nat},
  Audit.X7.Edge ids vs a b i → Audit.X7.mask a i = true
```

### 0552 · [Audit.X7.Edge.stop](../MCSPAudit/XWalk.lean#L49)

```lean
∀ {ids : Audit.Row} {vs : Audit.Rows} {a b : Audit.Row} {i : Nat},
  Audit.X7.Edge ids vs a b i → Audit.X7.mask b i = true
```

### 0553 · [Audit.X7.path](../MCSPAudit/XWalk.lean#L52)

```lean
∀ {ids : Audit.Row} {vs : Audit.Rows} {a z es : Audit.Row},
  Audit.X7.Walk ids vs a z es →
    es ⊆ ids ∧
      ∀ (v : Audit.Row), v ∈ vs → Audit.parity (Audit.X7.mask v) es = (a == v ^^ z == v)
```

### 0554 · [Audit.X7.hit](../MCSPAudit/XWalk.lean#L62)

```lean
∀ {ids : Audit.Row} {vs : Audit.Rows} {b z es : Audit.Row},
  Audit.X7.Walk ids vs b z es →
    ∀ (v : Audit.Row),
      b ≠ v →
        v ∈ vs →
          (∃ i, i ∈ es ∧ Audit.X7.mask v i = true) →
            ∃ t,
              Audit.X7.Walk ids vs b v t ∧
                List.length t ≤ List.length es ∧ List.head? t = List.head? es ∧ t ⊆ es
```

### 0555 · [Audit.X7.clean](../MCSPAudit/XWalk.lean#L78)

```lean
∀ {ids : Audit.Row} {vs : Audit.Rows} {r : Nat} {a z es : Audit.Row},
  List.Nodup ids →
    Audit.X7.Dist ids r vs →
      Audit.X7.Walk ids vs a z es →
        List.length es ≤ r →
          ∀ (i : Nat), i ∈ es → Audit.X7.mask a i = true → List.head? es = some i
```
