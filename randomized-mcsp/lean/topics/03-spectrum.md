# 03 · Spectral control of literal errors

[Catalogue](README.md) · [Guide](../README.md) · [Start in Section4](../MCSPAudit/Section4.lean)

16 modules · 86 theorems · Draft 4

Use a second coupling and Fourier moments to price the errors in a list of guessed literals.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[AdviceCost](#advicecost) · [AffineSample](#affinesample) · [Detection](#detection) · [Expand](#expand) · [Fourier](#fourier) · [GateWeights](#gateweights) · [Literal](#literal) · [LocalTest](#localtest) · [Moments](#moments) · [Residual](#residual) · [Section4](#section4) · [Six](#six) · [Spectrum](#spectrum) · [SquareDistance](#squaredistance) · [Sums](#sums) · [TestNoise](#testnoise)

## AdviceCost

[Module](../MCSPAudit/AdviceCost.lean) · 4 named theorems

### 0264 · [Audit.Spec.charge_cons](../MCSPAudit/AdviceCost.lean#L9)

```lean
∀ (Ω : List Audit.Bits) (ns : Audit.Spec.Noise) (o : Audit.Program.Wire)
  (g : Audit.Program.Op) (p : List Audit.Program.Op) (s : Audit.Cut.Env),
  Audit.Spec.charge Ω ns o (g :: p) s =
    (↑(Audit.Spec.wt o g p) * Audit.Spec.cost Ω ns fun x => Audit.Packing.out g (s x)) +
      Audit.Spec.charge Ω ns o p fun x => Audit.Program.step g (s x)
```

### 0265 · [Audit.Spec.fixed_advice](../MCSPAudit/AdviceCost.lean#L16)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {ns : Audit.Spec.Noise} {gap : Int},
  Audit.Spec.Spectrum Ω ids ns gap →
    Audit.Spec.Six Ω ids →
      ids.Nodup →
        0 < Audit.Spec.mass Ω →
          ids ≠ [] →
            ∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (s : Audit.Cut.Env)
              (i : Nat) (prev : Audit.Repair.Guesses),
              (∀ (j : Nat), (prev j).src ∈ ids) →
                ∃ w,
                  (∀ (j : Nat), (w j).src ∈ ids) ∧
                    (∀ (j : Nat), j < i → w j = prev j) ∧
                      2 * gap * ↑(Audit.total Ω fun x => Audit.Repair.errors o w x p i s) ≤
                        13 *
                          (3 * Audit.Spec.mass Ω * Audit.Spec.mass ns *
                              ↑(Audit.Spec.count o p) -
                            4 * Audit.Spec.charge Ω ns o p s)
```

### 0266 · [Audit.Spec.raw_bound](../MCSPAudit/AdviceCost.lean#L49)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {ns : Audit.Spec.Noise} {gap : Int},
  Audit.Spec.Spectrum Ω ids ns gap →
    Audit.Spec.Six Ω ids →
      ids.Nodup →
        0 < Audit.Spec.mass Ω →
          ids ≠ [] →
            ∀ (r : List Nat),
              (4 * Audit.Spec.joint Ω ns fun x y => ↑(Audit.Packing.dist r x y)) ≤
                3 * Audit.Spec.mass Ω * Audit.Spec.mass ns * Audit.Spec.mass r
```

### 0267 · [Audit.Spec.balanced_cost](../MCSPAudit/AdviceCost.lean#L64)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {ns : Audit.Spec.Noise} {gap : Int},
  Audit.Spec.Spectrum Ω ids ns gap →
    (4 * Audit.Spec.joint Ω ns fun x y => ↑(Audit.Packing.dist ids x y)) =
      3 * Audit.Spec.mass Ω * Audit.Spec.mass ns * Audit.Spec.mass ids
```

## AffineSample

[Module](../MCSPAudit/AffineSample.lean) · 5 named theorems

### 0268 · [Audit.Spec.mon_same](../MCSPAudit/AffineSample.lean#L7)

```lean
∀ {x y : Audit.Bits} {js : List Nat},
  Audit.Cut.EqOn x y js → Audit.Spec.mon js x = Audit.Spec.mon js y
```

### 0269 · [Audit.Spec.six_of_full](../MCSPAudit/AffineSample.lean#L15)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {r : Nat},
  Audit.Guards.Uniform Ω → Audit.Spec.projects Ω ids r → 6 ≤ r → Audit.Spec.Six Ω ids
```

### 0270 · [Audit.Spec.Test.test_spectrum](../MCSPAudit/AffineSample.lean#L51)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {js : List Audit.Spec.Test.Column} {D : Int},
  Audit.Spec.Test.Data Ω ids js D →
    Audit.Spec.Spectrum Ω ids (Audit.Spec.Test.noise ids js) (48 * D)
```

### 0271 · [Audit.Spec.Test.test_errors](../MCSPAudit/AffineSample.lean#L55)

```lean
∀ {Ω A : List Audit.Bits} {ids P : List Nat} {js : List Audit.Spec.Test.Column} {D : Int}
  {o : Audit.Program.Wire} {p : List Audit.Program.Op} {R b : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    Audit.Spec.Test.Data Ω ids js D →
      ids ≠ [] →
        ∀ {r : Nat},
          Audit.Spec.projects Ω ids r →
            6 ≤ r →
              have k := Audit.Packing.lossK p.length ids.length P.length R b;
              have τ := Audit.Packing.slack p.length ids.length k;
              ∃ w,
                (∀ (j : Nat), (w j).src ∈ ids) ∧
                  D * ↑(Audit.total Ω (Audit.Repair.U o p w)) ≤
                    26 * Audit.Spec.mass Ω * Audit.Spec.mass js * ↑τ
```

### 0272 · [Audit.Spec.Test.section_six](../MCSPAudit/AffineSample.lean#L67)

```lean
∀ {Ω A : List Audit.Bits} {ids P : List Nat} {js : List Audit.Spec.Test.Column} {D : Int}
  {o : Audit.Program.Wire} {p : List Audit.Program.Op} {R b : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    Audit.Spec.Test.Data Ω ids js D →
      ids ≠ [] →
        ∀ {B : Nat},
          3 ≤ B →
            Audit.Spec.projects Ω ids (2 * B + 1) →
              2 ≤ R →
                (∀ (w : Audit.Repair.Guesses),
                    (∀ (j : Nat), (w j).src ∈ ids) →
                      List.flatMap Audit.Repair.addresses
                          (Audit.Cut.prepared o p (Audit.Repair.advice w) B) ⊆
                        ids) →
                  have k := Audit.Packing.lossK p.length ids.length P.length R b;
                  have τ := Audit.Packing.slack p.length ids.length k;
                  ∃ w,
                    (∀ (j : Nat), (w j).src ∈ ids) ∧
                      D * ↑(Audit.total Ω (Audit.Repair.U o p w)) ≤
                          26 * Audit.Spec.mass Ω * Audit.Spec.mass js * ↑τ ∧
                        D *
                            (7 * ↑(Ω.length * Audit.Program.ands p) +
                              16 * ↑(Ω.length * ids.length)) ≤
                          8 *
                            (D *
                                ↑(Ω.length * p.length +
                                          2 *
                                            (Ω.length * P.length +
                                              Ω.length *
                                                Audit.Packing.columnBits A.length b) +
                                        3 * Ω.length +
                                      25 * (Ω.length * Audit.Repair.H o p w B) +
                                    44 * (Ω.length * τ)) +
                              6188 * Audit.Spec.mass Ω * Audit.Spec.mass js * ↑τ)
```

## Detection

[Module](../MCSPAudit/Detection.lean) · 5 named theorems

### 0273 · [Audit.Spec.Test.evaluate](../MCSPAudit/Detection.lean#L17)

```lean
∀ {ids : List Nat} {js : List Audit.Spec.Test.Column} {inputs : List Audit.Bits} {i : Nat},
  i ∈ ids →
    ∀ (f : Audit.Packing.Signal),
      Audit.Spec.Test.Linear f →
        f (Audit.Spec.Test.one ids) = true →
          (∀ (x : Audit.Bits), x ∈ inputs → f x = x i) →
            (∀ (j : Audit.Spec.Test.Column),
                j ∈ js →
                  f (Audit.Spec.Test.mc ids j) =
                    (f (Audit.Spec.Test.ma ids j) && f (Audit.Spec.Test.mb ids j))) →
              ∀ {x : Audit.Bits}, Audit.Spec.Test.Built ids js inputs x → f x = x i
```

### 0274 · [Audit.Spec.Test.square_term](../MCSPAudit/Detection.lean#L27)

```lean
∀ {Ω : List Audit.Bits} {l : List Audit.Packing.Signal} (f : Audit.Packing.Signal),
  f ∈ l →
    ∀ (g : Audit.Packing.Signal),
      Audit.Spec.dot Ω g f ^ 2 ≤ Audit.Spec.sm l fun c => Audit.Spec.dot Ω g c ^ 2
```

### 0275 · [Audit.Spec.Test.no_duplicate](../MCSPAudit/Detection.lean#L34)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {rest : List Audit.Packing.Signal},
  Audit.Spec.Table Ω (Audit.Spec.basis ids rest) →
    0 < Audit.Spec.mass Ω →
      ∀ (i : Nat),
        i ∈ ids →
          ∀ (f : Audit.Packing.Signal),
            f ∈ rest → ∀ (a : Bool), (∀ (x : Audit.Bits), x ∈ Ω → f x = (x i ^^ a)) → False
```

### 0276 · [Audit.Spec.Test.detects](../MCSPAudit/Detection.lean#L59)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {js : List Audit.Spec.Test.Column}
  {inputs : List Audit.Bits} {rest : List Audit.Packing.Signal},
  Audit.Spec.Test.Generator Ω ids js inputs →
    Audit.Spec.Table Ω (Audit.Spec.basis ids rest) →
      0 < Ω.length →
        ∀ (f : Audit.Packing.Signal),
          f ∈ rest →
            Audit.Spec.Test.Linear f →
              f (Audit.Spec.Test.one ids) = true →
                ∃ j,
                  j ∈ js ∧
                    f (Audit.Spec.Test.mc ids j) ≠
                      (f (Audit.Spec.Test.ma ids j) && f (Audit.Spec.Test.mb ids j))
```

### 0277 · [Audit.Spec.Test.certificate](../MCSPAudit/Detection.lean#L77)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {js : List Audit.Spec.Test.Column} {D : Int}
  {C S : Audit.Spec.Test.Word → Prop} {inputs : List Audit.Bits}
  {rest : List Audit.Packing.Signal},
  Audit.Spec.Test.SquareCode ids js D C S →
    Audit.Spec.Test.Generator Ω ids js inputs →
      ids.Nodup →
        Audit.Guards.Uniform Ω →
          0 < Ω.length →
            (∀ (j : Audit.Spec.Test.Column),
                j ∈ js →
                  ∀ (p : Audit.Spec.Test.Triple × Audit.Spec.Test.Triple),
                    p ∈ Audit.Spec.Test.draws →
                      ∃ x, x ∈ Ω ∧ Audit.Spec.Test.move ids j p x ∈ Ω) →
              0 < D →
                D ≤ Audit.Spec.mass js →
                  Audit.Spec.Table Ω (Audit.Spec.basis ids rest) →
                    (∀ (f : Audit.Packing.Signal), f ∈ rest → Audit.Spec.Test.Linear f) →
                      Audit.Spec.Test.Data Ω ids js D
```

## Expand

[Module](../MCSPAudit/Expand.lean) · 3 named theorems

### 0278 · [Audit.Spec.expand2](../MCSPAudit/Expand.lean#L6)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat},
  Audit.Spec.Six Ω ids →
    ∀ {i : Nat},
      i ∈ ids →
        ∀ (t : List Nat),
          t ⊆ ids →
            ¬i ∈ t →
              ∀ (a : Nat → Int),
                Audit.Spec.mom Ω (i :: t) a 2 =
                  Audit.Spec.mass Ω * a i ^ 2 + Audit.Spec.mom Ω t a 2
```

### 0279 · [Audit.Spec.expand4](../MCSPAudit/Expand.lean#L21)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat},
  Audit.Spec.Six Ω ids →
    ∀ {i : Nat},
      i ∈ ids →
        ∀ (t : List Nat),
          t ⊆ ids →
            ¬i ∈ t →
              ∀ (a : Nat → Int),
                Audit.Spec.mom Ω (i :: t) a 4 =
                  Audit.Spec.mass Ω * a i ^ 4 + 6 * a i ^ 2 * Audit.Spec.mom Ω t a 2 +
                    Audit.Spec.mom Ω t a 4
```

### 0280 · [Audit.Spec.expand6](../MCSPAudit/Expand.lean#L38)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat},
  Audit.Spec.Six Ω ids →
    ∀ {i : Nat},
      i ∈ ids →
        ∀ (t : List Nat),
          t ⊆ ids →
            ¬i ∈ t →
              ∀ (a : Nat → Int),
                Audit.Spec.mom Ω (i :: t) a 6 =
                  Audit.Spec.mass Ω * a i ^ 6 + 15 * a i ^ 4 * Audit.Spec.mom Ω t a 2 +
                      15 * a i ^ 2 * Audit.Spec.mom Ω t a 4 +
                    Audit.Spec.mom Ω t a 6
```

## Fourier

[Module](../MCSPAudit/Fourier.lean) · 5 named theorems

### 0281 · [Audit.Spec.sperm](../MCSPAudit/Fourier.lean#L8)

```lean
∀ {α : Type} {l r : List α}, l.Perm r → ∀ (f : α → Int), Audit.Spec.sm l f = Audit.Spec.sm r f
```

### 0282 · [Audit.Spec.off](../MCSPAudit/Fourier.lean#L24)

```lean
∀ {Ω : List Audit.Bits} {bs : List Audit.Packing.Signal},
  Audit.Spec.Table Ω bs →
    ∀ {x y : Audit.Bits},
      x ∈ Ω →
        y ∈ Ω →
          x ≠ y →
            (Audit.Spec.sm bs fun c => Audit.Spec.sign (c x) * Audit.Spec.sign (c y)) = 0
```

### 0283 · [Audit.Spec.invert](../MCSPAudit/Fourier.lean#L32)

```lean
∀ {Ω : List Audit.Bits} {bs : List Audit.Packing.Signal},
  Audit.Spec.Table Ω bs →
    ∀ (f : Audit.Packing.Signal) {y : Audit.Bits},
      y ∈ Ω →
        (Audit.Spec.sm bs fun c => Audit.Spec.dot Ω f c * Audit.Spec.sign (c y)) =
          Audit.Spec.mass Ω * Audit.Spec.sign (f y)
```

### 0284 · [Audit.Spec.parseval](../MCSPAudit/Fourier.lean#L52)

```lean
∀ {Ω : List Audit.Bits} {bs : List Audit.Packing.Signal},
  Audit.Spec.Table Ω bs →
    ∀ (f : Audit.Packing.Signal),
      (Audit.Spec.sm bs fun c => Audit.Spec.dot Ω f c ^ 2) = Audit.Spec.mass Ω ^ 2
```

### 0285 · [Audit.Spec.diagonal](../MCSPAudit/Fourier.lean#L75)

```lean
∀ {Ω : List Audit.Bits} {bs : List Audit.Packing.Signal},
  Audit.Spec.Table Ω bs →
    ∀ (ns : Audit.Spec.Noise),
      (∀ (u : Audit.Bits → Audit.Bits), u ∈ ns → ∀ (x : Audit.Bits), x ∈ Ω → u x ∈ Ω) →
        ∀ (v : Audit.Packing.Signal → Int),
          (∀ (c : Audit.Packing.Signal), c ∈ bs → Audit.Spec.eigen Ω ns c (v c)) →
            ∀ (f : Audit.Packing.Signal),
              Audit.Spec.mass Ω * Audit.Spec.corr Ω ns f =
                Audit.Spec.sm bs fun c => v c * Audit.Spec.dot Ω f c ^ 2
```

## GateWeights

[Module](../MCSPAudit/GateWeights.lean) · 4 named theorems

### 0286 · [Audit.Spec.rewrite_count](../MCSPAudit/GateWeights.lean#L13)

```lean
∀ (g : Audit.Program.Op) (us : List Nat) (x y : Audit.Bits),
  (Audit.Packing.unusedBy g.dst us).length + List.count g.dst us = us.length ∧
    Audit.Packing.dist us (Audit.Program.step g x) (Audit.Program.step g y) =
      Audit.Packing.dist (Audit.Packing.unusedBy g.dst us) x y +
        List.count g.dst us *
          Audit.Packing.diff (Audit.Packing.out g x) (Audit.Packing.out g y)
```

### 0287 · [Audit.Spec.physical](../MCSPAudit/GateWeights.lean#L34)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op),
  Audit.Repair.Live o p →
    ∀ (x y : Audit.Bits),
      (Audit.Packing.demand o p).length + Audit.Spec.count o p = p.length + 1 ∧
        Audit.Packing.incidence p x y +
            Audit.Packing.diff (Audit.Program.run o p x) (Audit.Program.run o p y) =
          Audit.Packing.changes p x y + Audit.Packing.dist (Audit.Packing.demand o p) x y +
            Audit.Spec.gd o p x y
```

### 0288 · [Audit.Spec.weighted_inputs](../MCSPAudit/GateWeights.lean#L54)

```lean
∀ (Ω : List Audit.Bits) (ns : Audit.Spec.Noise) (t : List Nat),
  (Audit.Spec.joint Ω ns fun x y => ↑(Audit.Packing.dist t x y)) =
    Audit.Spec.sm t fun i => Audit.Spec.cost Ω ns (Audit.Spec.raw i)
```

### 0289 · [Audit.Spec.D_lower](../MCSPAudit/GateWeights.lean#L63)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {p : List Audit.Program.Op}
  {ids P : List Nat} {R b : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    ∃ r,
      ids.length + r.length + Audit.Spec.count o p = p.length + 1 ∧
        ∀ (x : Audit.Bits),
          x ∈ Ω →
            ∀ (y : Audit.Bits),
              y ∈ Ω →
                Audit.Packing.dist ids x y ≤
                  Audit.Packing.dist r x y + Audit.Spec.gd o p x y +
                    Audit.Packing.lossK p.length ids.length P.length R b
```

## Literal

[Module](../MCSPAudit/Literal.lean) · 5 named theorems

### 0290 · [Audit.Spec.choose_max](../MCSPAudit/Literal.lean#L8)

```lean
∀ (ids : List Nat) (a : Nat → Int), ids ≠ [] → ∃ i, i ∈ ids ∧ ∀ (j : Nat), j ∈ ids → a j ≤ a i
```

### 0291 · [Audit.Spec.max_control](../MCSPAudit/Literal.lean#L28)

```lean
∀ (ids : List Nat) (a : Nat → Int) (i : Nat),
  (∀ (j : Nat), j ∈ ids → a j ^ 2 ≤ a i ^ 2) →
    2 * Audit.Spec.energy ids a * (Audit.Spec.energy ids a - a i ^ 2) ≤
      Audit.Spec.variance ids a
```

### 0292 · [Audit.Spec.orient](../MCSPAudit/Literal.lean#L40)

```lean
∀ (Ω : List Audit.Bits) (f : Audit.Packing.Signal) (i : Nat),
  ∃ w,
    w.src = i ∧
      have r := Audit.Spec.mass Ω - 2 * Audit.Spec.mistakes Ω f w;
      0 ≤ r ∧ r ≤ Audit.Spec.mass Ω ∧ r ^ 2 = Audit.Spec.coef Ω f i ^ 2
```

### 0293 · [Audit.Spec.numeric](../MCSPAudit/Literal.lean#L60)

```lean
∀ (m d r v : Int),
  0 < m →
    0 ≤ r →
      r ≤ m →
        2 * d * (d - r ^ 2) ≤ v →
          v ≤ 12 * m ^ 2 * (m ^ 2 - d) → m * (m - r) ≤ 13 * (m ^ 2 - d)
```

### 0294 · [Audit.Spec.literal](../MCSPAudit/Literal.lean#L75)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat},
  Audit.Spec.Six Ω ids →
    ids.Nodup →
      0 < Audit.Spec.mass Ω →
        ids ≠ [] →
          ∀ (f : Audit.Packing.Signal),
            ∃ w,
              w.src ∈ ids ∧
                2 * Audit.Spec.mass Ω * Audit.Spec.mistakes Ω f w ≤
                  13 * (Audit.Spec.mass Ω ^ 2 - Audit.Spec.energy ids (Audit.Spec.coef Ω f))
```

## LocalTest

[Module](../MCSPAudit/LocalTest.lean) · 4 named theorems

### 0295 · [Audit.Spec.Test.local_spectrum](../MCSPAudit/LocalTest.lean#L27)

```lean
∀ (l a b c : Bool),
  Audit.Spec.Test.blockSum l a b c =
    if l = true then if c = (a && b) then -32 else -8
    else if (!a && !b && !c) = true then 64 else 16
```

### 0296 · [Audit.Spec.Test.polynomial](../MCSPAudit/LocalTest.lean#L33)

```lean
∀ (p : Audit.Spec.Test.Draw) (a b : Bool),
  Audit.Spec.Test.test p a b = Audit.Spec.Test.poly p true a b (a && b)
```

### 0297 · [Audit.Spec.Test.scalar](../MCSPAudit/LocalTest.lean#L51)

```lean
∀ {f : Audit.Packing.Signal},
  Audit.Spec.Test.Linear f →
    ∀ (b : Bool) (x : Audit.Bits), f (Audit.Spec.Test.times b x) = (b && f x)
```

### 0298 · [Audit.Spec.Test.action](../MCSPAudit/LocalTest.lean#L58)

```lean
∀ (ids : List Nat) (j : Audit.Spec.Test.Column) (p : Audit.Spec.Test.Draw)
  (f : Audit.Packing.Signal),
  Audit.Spec.Test.Linear f →
    f (Audit.Spec.Test.mask ids j p) =
      Audit.Spec.Test.poly p (f (Audit.Spec.Test.one ids)) (f (Audit.Spec.Test.ma ids j))
        (f (Audit.Spec.Test.mb ids j)) (f (Audit.Spec.Test.mc ids j))
```

## Moments

[Module](../MCSPAudit/Moments.lean) · 5 named theorems

### 0299 · [Audit.Spec.growth](../MCSPAudit/Moments.lean#L7)

```lean
∀ (t : List Nat) (a : Nat → Int) (i : Nat),
  Audit.Spec.energy (i :: t) a = a i ^ 2 + Audit.Spec.energy t a ∧
    Audit.Spec.variance (i :: t) a =
      Audit.Spec.variance t a + 4 * a i ^ 2 * Audit.Spec.energy t a
```

### 0300 · [Audit.Spec.epos](../MCSPAudit/Moments.lean#L12)

```lean
∀ (t : List Nat) (a : Nat → Int), 0 ≤ Audit.Spec.energy t a
```

### 0301 · [Audit.Spec.vbound](../MCSPAudit/Moments.lean#L15)

```lean
∀ (t : List Nat) (a : Nat → Int), Audit.Spec.variance t a ≤ 2 * Audit.Spec.energy t a ^ 2
```

### 0302 · [Audit.Spec.algebra6](../MCSPAudit/Moments.lean#L19)

```lean
∀ (m d v u : Int),
  0 ≤ m →
    0 ≤ d →
      0 ≤ u →
        v ≤ 2 * d ^ 2 →
          m * u ^ 3 + 15 * u ^ 2 * (m * d) + 15 * u * (m * (d ^ 2 + v)) +
              m * (d ^ 3 + 7 * d * v) ≤
            m * ((u + d) ^ 3 + 7 * (u + d) * (v + 4 * u * d))
```

### 0303 · [Audit.Spec.moments](../MCSPAudit/Moments.lean#L30)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat},
  Audit.Spec.Six Ω ids →
    ∀ (a : Nat → Int) (t : List Nat),
      t ⊆ ids →
        t.Nodup →
          have d := Audit.Spec.energy t a;
          have v := Audit.Spec.variance t a;
          Audit.Spec.mom Ω t a 2 = Audit.Spec.mass Ω * d ∧
            Audit.Spec.mom Ω t a 4 = Audit.Spec.mass Ω * (d ^ 2 + v) ∧
              Audit.Spec.mom Ω t a 6 ≤ Audit.Spec.mass Ω * (d ^ 3 + 7 * d * v)
```

## Residual

[Module](../MCSPAudit/Residual.lean) · 5 named theorems

### 0304 · [Audit.Spec.proj](../MCSPAudit/Residual.lean#L5)

```lean
∀ (Ω : List Audit.Bits) (ids : List Nat) (f : Audit.Packing.Signal),
  (Audit.Spec.sm Ω fun x =>
      Audit.Spec.sign (f x) * Audit.Spec.lin ids (Audit.Spec.coef Ω f) x) =
    Audit.Spec.energy ids (Audit.Spec.coef Ω f)
```

### 0305 · [Audit.Spec.energy_le](../MCSPAudit/Residual.lean#L17)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat},
  Audit.Spec.Six Ω ids →
    ids.Nodup →
      0 < Audit.Spec.mass Ω →
        ∀ (f : Audit.Packing.Signal),
          Audit.Spec.energy ids (Audit.Spec.coef Ω f) ≤ Audit.Spec.mass Ω ^ 2
```

### 0306 · [Audit.Spec.sos](../MCSPAudit/Residual.lean#L37)

```lean
∀ (m d t : Int) (b : Bool),
  24 * m ^ 2 * (t ^ 4 - (m ^ 2 + d) * t ^ 2 + m ^ 2 * d) ≤
    144 * m ^ 4 * (t ^ 2 - 2 * m * (Audit.Spec.sign b * t) + m ^ 2) +
      2 * (t ^ 6 + (m ^ 2 - 2 * d) * t ^ 4 + (d ^ 2 - 2 * d * m ^ 2) * t ^ 2 + m ^ 2 * d ^ 2)
```

### 0307 · [Audit.Spec.simplify_sos](../MCSPAudit/Residual.lean#L51)

```lean
∀ (m d v w : Int),
  0 < m →
    d ≤ m ^ 2 →
      w ≤ m * (d ^ 3 + 7 * d * v) →
        24 * m ^ 2 * (m * (d ^ 2 + v) - (m ^ 2 + d) * (m * d) + m * (m ^ 2 * d)) ≤
            144 * m ^ 4 * (m * d - 2 * m * d + m * m ^ 2) +
              2 *
                (w + (m ^ 2 - 2 * d) * (m * (d ^ 2 + v)) + (d ^ 2 - 2 * d * m ^ 2) * (m * d) +
                  m * (m ^ 2 * d ^ 2)) →
          v ≤ 12 * m ^ 2 * (m ^ 2 - d)
```

### 0308 · [Audit.Spec.small_variance](../MCSPAudit/Residual.lean#L66)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat},
  Audit.Spec.Six Ω ids →
    ids.Nodup →
      0 < Audit.Spec.mass Ω →
        ∀ (f : Audit.Packing.Signal),
          Audit.Spec.variance ids (Audit.Spec.coef Ω f) ≤
            12 * Audit.Spec.mass Ω ^ 2 *
              (Audit.Spec.mass Ω ^ 2 - Audit.Spec.energy ids (Audit.Spec.coef Ω f))
```

## Section4

[Module](../MCSPAudit/Section4.lean) · 3 named theorems

### 0309 · [Audit.Spec.coupled_lower](../MCSPAudit/Section4.lean#L8)

```lean
∀ {Ω A : List Audit.Bits} {ids P : List Nat} {ns : Audit.Spec.Noise} {gap : Int}
  {o : Audit.Program.Wire} {p : List Audit.Program.Op} {R b : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    Audit.Spec.Spectrum Ω ids ns gap →
      Audit.Spec.Six Ω ids →
        ids ≠ [] →
          have k := Audit.Packing.lossK p.length ids.length P.length R b;
          3 * Audit.Spec.mass Ω * Audit.Spec.mass ns * ↑(Audit.Spec.count o p) -
              4 * Audit.Spec.charge Ω ns o p id ≤
            Audit.Spec.mass Ω * Audit.Spec.mass ns *
              (3 * (↑p.length + 1 - 2 * Audit.Spec.mass ids) + 4 * ↑k)
```

### 0310 · [Audit.Spec.weighted_errors](../MCSPAudit/Section4.lean#L28)

```lean
∀ {Ω A : List Audit.Bits} {ids P : List Nat} {ns : Audit.Spec.Noise} {gap : Int}
  {o : Audit.Program.Wire} {p : List Audit.Program.Op} {R b : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    Audit.Spec.Spectrum Ω ids ns gap →
      Audit.Spec.Six Ω ids →
        ids ≠ [] →
          have k := Audit.Packing.lossK p.length ids.length P.length R b;
          have τ := Audit.Packing.slack p.length ids.length k;
          ∃ w,
            (∀ (j : Nat), (w j).src ∈ ids) ∧
              2 * gap * ↑(Audit.total Ω (Audit.Repair.U o p w)) ≤
                  13 * Audit.Spec.mass Ω * Audit.Spec.mass ns * (3 * ↑τ - 2 * ↑k) ∧
                2 * gap * ↑(Audit.total Ω (Audit.Repair.U o p w)) ≤
                  39 * Audit.Spec.mass Ω * Audit.Spec.mass ns * ↑τ
```

### 0311 · [Audit.Spec.repairs](../MCSPAudit/Section4.lean#L54)

```lean
∀ {Ω A : List Audit.Bits} {ids P : List Nat} {ns : Audit.Spec.Noise} {gap : Int}
  {o : Audit.Program.Wire} {p : List Audit.Program.Op} {R b : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    Audit.Spec.Spectrum Ω ids ns gap →
      Audit.Spec.Six Ω ids →
        ids ≠ [] →
          Audit.Guards.Uniform Ω →
            ∀ {B : Nat},
              0 < B →
                (∀ (w : Audit.Repair.Guesses),
                    (∀ (j : Nat), (w j).src ∈ ids) →
                      Audit.Repair.Projections Ω
                        (Audit.Cut.prepared o p (Audit.Repair.advice w) B) B) →
                  have k := Audit.Packing.lossK p.length ids.length P.length R b;
                  have τ := Audit.Packing.slack p.length ids.length k;
                  ∃ w,
                    (∀ (j : Nat), (w j).src ∈ ids) ∧
                      2 * gap * ↑(Audit.total Ω (Audit.Repair.U o p w)) ≤
                          39 * Audit.Spec.mass Ω * Audit.Spec.mass ns * ↑τ ∧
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

## Six

[Module](../MCSPAudit/Six.lean) · 2 named theorems

### 0312 · [Audit.Spec.vanish](../MCSPAudit/Six.lean#L13)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat},
  Audit.Spec.Six Ω ids →
    ∀ {i : Nat},
      i ∈ ids →
        ∀ (t : List Nat),
          t ⊆ ids →
            ¬i ∈ t →
              ∀ (a : Nat → Int) (k : Nat) (js : List Nat),
                js ⊆ t →
                  js.length + k ≤ 5 →
                    (Audit.Spec.sm Ω fun x =>
                        Audit.Spec.z i x * Audit.Spec.mon js x * Audit.Spec.lin t a x ^ k) =
                      0
```

### 0313 · [Audit.Spec.odd_zero](../MCSPAudit/Six.lean#L40)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat},
  Audit.Spec.Six Ω ids →
    ∀ {i : Nat},
      i ∈ ids →
        ∀ (t : List Nat),
          t ⊆ ids →
            ¬i ∈ t →
              ∀ (a : Nat → Int) (k : Nat),
                k ≤ 5 →
                  (Audit.Spec.sm Ω fun x => Audit.Spec.z i x * Audit.Spec.lin t a x ^ k) = 0
```

## Spectrum

[Module](../MCSPAudit/Spectrum.lean) · 7 named theorems

### 0314 · [Audit.Spec.closed](../MCSPAudit/Spectrum.lean#L18)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {ns : Audit.Spec.Noise} {gap : Int},
  Audit.Spec.Spectrum Ω ids ns gap →
    ∀ {u : Audit.Bits → Audit.Bits}, u ∈ ns → ∀ {x : Audit.Bits}, x ∈ Ω → u x ∈ Ω
```

### 0315 · [Audit.Spec.split_energy](../MCSPAudit/Spectrum.lean#L21)

```lean
∀ (ids : List Nat) (rest : List Audit.Packing.Signal) (Ω : List Audit.Bits)
  (f : Audit.Packing.Signal),
  (Audit.Spec.sm (Audit.Spec.basis ids rest) fun c => Audit.Spec.dot Ω f c ^ 2) =
    Audit.Spec.energy ids (Audit.Spec.coef Ω f) +
      Audit.Spec.sm rest fun c => Audit.Spec.dot Ω f c ^ 2
```

### 0316 · [Audit.Spec.spectral](../MCSPAudit/Spectrum.lean#L26)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {ns : Audit.Spec.Noise} {gap : Int},
  Audit.Spec.Spectrum Ω ids ns gap →
    ∀ (f : Audit.Packing.Signal),
      gap * (Audit.Spec.mass Ω ^ 2 - Audit.Spec.energy ids (Audit.Spec.coef Ω f)) ≤
        Audit.Spec.mass ns * Audit.Spec.mass Ω ^ 2 +
          2 * Audit.Spec.mass Ω * Audit.Spec.corr Ω ns f
```

### 0317 · [Audit.Spec.coordinate](../MCSPAudit/Spectrum.lean#L44)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {ns : Audit.Spec.Noise} {gap : Int},
  Audit.Spec.Spectrum Ω ids ns gap →
    ∀ (i : Nat),
      i ∈ ids →
        2 * Audit.Spec.corr Ω ns (Audit.Spec.raw i) + Audit.Spec.mass ns * Audit.Spec.mass Ω =
          0
```

### 0318 · [Audit.Spec.corr_cost](../MCSPAudit/Spectrum.lean#L60)

```lean
∀ (Ω : List Audit.Bits) (ns : Audit.Spec.Noise) (f : Audit.Packing.Signal),
  Audit.Spec.corr Ω ns f = Audit.Spec.mass Ω * Audit.Spec.mass ns - 2 * Audit.Spec.cost Ω ns f
```

### 0319 · [Audit.Spec.input_cost](../MCSPAudit/Spectrum.lean#L65)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {ns : Audit.Spec.Noise} {gap : Int},
  Audit.Spec.Spectrum Ω ids ns gap →
    ∀ (i : Nat),
      i ∈ ids →
        4 * Audit.Spec.cost Ω ns (Audit.Spec.raw i) =
          3 * Audit.Spec.mass Ω * Audit.Spec.mass ns
```

### 0320 · [Audit.Spec.local_repair](../MCSPAudit/Spectrum.lean#L71)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {ns : Audit.Spec.Noise} {gap : Int},
  Audit.Spec.Spectrum Ω ids ns gap →
    Audit.Spec.Six Ω ids →
      ids.Nodup →
        0 < Audit.Spec.mass Ω →
          ids ≠ [] →
            ∀ (f : Audit.Packing.Signal),
              ∃ w,
                w.src ∈ ids ∧
                  2 * gap * Audit.Spec.mistakes Ω f w ≤
                    13 *
                      (3 * Audit.Spec.mass Ω * Audit.Spec.mass ns -
                        4 * Audit.Spec.cost Ω ns f)
```

## SquareDistance

[Module](../MCSPAudit/SquareDistance.lean) · 3 named theorems

### 0321 · [Audit.Spec.Test.linear_word](../MCSPAudit/SquareDistance.lean#L12)

```lean
∀ {C : Audit.Spec.Test.Word → Prop},
  Audit.Spec.Test.Space C →
    ∀ (ids : List Nat),
      ids.Nodup →
        ∀ (x : Audit.Spec.Test.Column → Audit.Bits),
          (∀ (i : Nat), i ∈ ids → C fun j => x j i) →
            ∀ (f : Audit.Packing.Signal),
              Audit.Spec.Test.Linear f → C fun j => f (Audit.Spec.Test.restrictTo ids (x j))
```

### 0322 · [Audit.Spec.Test.in_square](../MCSPAudit/SquareDistance.lean#L58)

```lean
∀ {ids : List Nat} {js : List Audit.Spec.Test.Column} {D : Int}
  {C S : Audit.Spec.Test.Word → Prop},
  Audit.Spec.Test.SquareCode ids js D C S →
    ids.Nodup →
      ∀ (f : Audit.Packing.Signal),
        Audit.Spec.Test.Linear f → S (Audit.Spec.Test.failure ids f)
```

### 0323 · [Audit.Spec.Test.from_square](../MCSPAudit/SquareDistance.lean#L71)

```lean
∀ {ids : List Nat} {js : List Audit.Spec.Test.Column} {D : Int}
  {C S : Audit.Spec.Test.Word → Prop} {Ω : List Audit.Bits},
  Audit.Spec.Test.SquareCode ids js D C S →
    ids.Nodup →
      Audit.Guards.Uniform Ω →
        (∀ (j : Audit.Spec.Test.Column),
            j ∈ js →
              ∀ (p : Audit.Spec.Test.Triple × Audit.Spec.Test.Triple),
                p ∈ Audit.Spec.Test.draws → ∃ x, x ∈ Ω ∧ Audit.Spec.Test.move ids j p x ∈ Ω) →
          0 < D →
            D ≤ Audit.Spec.mass js →
              ∀ (rest : List Audit.Packing.Signal),
                Audit.Spec.Table Ω (Audit.Spec.basis ids rest) →
                  (∀ (f : Audit.Packing.Signal), f ∈ rest → Audit.Spec.Test.Linear f) →
                    (∀ (f : Audit.Packing.Signal),
                        f ∈ rest →
                          f (Audit.Spec.Test.one ids) = true →
                            ∃ j,
                              j ∈ js ∧
                                f (Audit.Spec.Test.mc ids j) ≠
                                  (f (Audit.Spec.Test.ma ids j) &&
                                    f (Audit.Spec.Test.mb ids j))) →
                      Audit.Spec.Test.Data Ω ids js D
```

## Sums

[Module](../MCSPAudit/Sums.lean) · 19 named theorems

### 0324 · [Audit.Spec.snil](../MCSPAudit/Sums.lean#L8)

```lean
∀ {α : Type} (f : α → Int), Audit.Spec.sm [] f = 0
```

### 0325 · [Audit.Spec.sc](../MCSPAudit/Sums.lean#L9)

```lean
∀ {α : Type} (x : α) (l : List α) (f : α → Int),
  Audit.Spec.sm (x :: l) f = f x + Audit.Spec.sm l f
```

### 0326 · [Audit.Spec.seq](../MCSPAudit/Sums.lean#L11)

```lean
∀ {α : Type} (l : List α) {f g : α → Int},
  (∀ (x : α), x ∈ l → f x = g x) → Audit.Spec.sm l f = Audit.Spec.sm l g
```

### 0327 · [Audit.Spec.sle](../MCSPAudit/Sums.lean#L13)

```lean
∀ {α : Type} (l : List α) {f g : α → Int},
  (∀ (x : α), x ∈ l → f x ≤ g x) → Audit.Spec.sm l f ≤ Audit.Spec.sm l g
```

### 0328 · [Audit.Spec.konst](../MCSPAudit/Sums.lean#L19)

```lean
∀ {α : Type} (l : List α) (a : Int), (Audit.Spec.sm l fun x => a) = Audit.Spec.mass l * a
```

### 0329 · [Audit.Spec.nn](../MCSPAudit/Sums.lean#L23)

```lean
∀ {α : Type} (l : List α) {f : α → Int}, (∀ (x : α), x ∈ l → 0 ≤ f x) → 0 ≤ Audit.Spec.sm l f
```

### 0330 · [Audit.Spec.sa](../MCSPAudit/Sums.lean#L26)

```lean
∀ {α : Type} (l : List α) (f g : α → Int),
  (Audit.Spec.sm l fun x => f x + g x) = Audit.Spec.sm l f + Audit.Spec.sm l g
```

### 0331 · [Audit.Spec.ss](../MCSPAudit/Sums.lean#L29)

```lean
∀ {α : Type} (l : List α) (f g : α → Int),
  (Audit.Spec.sm l fun x => f x - g x) = Audit.Spec.sm l f - Audit.Spec.sm l g
```

### 0332 · [Audit.Spec.sl](../MCSPAudit/Sums.lean#L32)

```lean
∀ {α : Type} (l : List α) (a : Int) (f : α → Int),
  (Audit.Spec.sm l fun x => a * f x) = a * Audit.Spec.sm l f
```

### 0333 · [Audit.Spec.sr](../MCSPAudit/Sums.lean#L35)

```lean
∀ {α : Type} (l : List α) (a : Int) (f : α → Int),
  (Audit.Spec.sm l fun x => f x * a) = Audit.Spec.sm l f * a
```

### 0334 · [Audit.Spec.swap](../MCSPAudit/Sums.lean#L38)

```lean
∀ {α β : Type} (l : List α) (t : List β) (f : α → β → Int),
  (Audit.Spec.sm l fun i => Audit.Spec.sm t (f i)) =
    Audit.Spec.sm t fun j => Audit.Spec.sm l fun i => f i j
```

### 0335 · [Audit.Spec.sapp](../MCSPAudit/Sums.lean#L43)

```lean
∀ {α : Type} (l r : List α) (f : α → Int),
  Audit.Spec.sm (l ++ r) f = Audit.Spec.sm l f + Audit.Spec.sm r f
```

### 0336 · [Audit.Spec.smap](../MCSPAudit/Sums.lean#L45)

```lean
∀ {α β : Type} (l : List α) (g : α → β) (f : β → Int),
  Audit.Spec.sm (List.map g l) f = Audit.Spec.sm l fun x => f (g x)
```

### 0337 · [Audit.Spec.sq](../MCSPAudit/Sums.lean#L47)

```lean
∀ (x : Int), 0 ≤ x ^ 2
```

### 0338 · [Audit.Spec.mass_pos](../MCSPAudit/Sums.lean#L52)

```lean
∀ {α : Type} {l : List α}, 0 < l.length → 0 < Audit.Spec.mass l
```

### 0339 · [Audit.Spec.total_cast](../MCSPAudit/Sums.lean#L53)

```lean
∀ (l : List Audit.Bits) (f : Audit.Bits → Nat),
  ↑(Audit.total l f) = Audit.Spec.sm l fun x => ↑(f x)
```

### 0340 · [Audit.Spec.s2](../MCSPAudit/Sums.lean#L63)

```lean
∀ (b : Bool), Audit.Spec.sign b ^ 2 = 1
```

### 0341 · [Audit.Spec.sprod](../MCSPAudit/Sums.lean#L64)

```lean
∀ (b : Bool), Audit.Spec.sign b * Audit.Spec.sign b = 1
```

### 0342 · [Audit.Spec.sdiff](../MCSPAudit/Sums.lean#L65)

```lean
∀ (a b : Bool), Audit.Spec.sign a * Audit.Spec.sign b = 1 - 2 * ↑(Audit.Packing.diff a b)
```

## TestNoise

[Module](../MCSPAudit/TestNoise.lean) · 7 named theorems

### 0343 · [Audit.Spec.Test.noise_size](../MCSPAudit/TestNoise.lean#L15)

```lean
∀ (ids : List Nat) (js : List Audit.Spec.Test.Column),
  Audit.Spec.mass (Audit.Spec.Test.noise ids js) = 64 * Audit.Spec.mass js
```

### 0344 · [Audit.Spec.Test.eigen_test](../MCSPAudit/TestNoise.lean#L24)

```lean
∀ (Ω : List Audit.Bits) (ids : List Nat) (js : List Audit.Spec.Test.Column)
  (f : Audit.Packing.Signal),
  Audit.Spec.Test.Linear f →
    Audit.Spec.eigen Ω (Audit.Spec.Test.noise ids js) f (Audit.Spec.Test.value ids js f)
```

### 0345 · [Audit.Spec.Test.on_input](../MCSPAudit/TestNoise.lean#L41)

```lean
∀ (ids : List Nat) (js : List Audit.Spec.Test.Column) (i : Nat),
  i ∈ ids →
    2 * Audit.Spec.Test.value ids js (Audit.Spec.raw i) +
        Audit.Spec.mass (Audit.Spec.Test.noise ids js) =
      0
```

### 0346 · [Audit.Spec.Test.odd_spectrum](../MCSPAudit/TestNoise.lean#L50)

```lean
∀ (ids : List Nat) (js : List Audit.Spec.Test.Column) (f : Audit.Packing.Signal),
  f (Audit.Spec.Test.one ids) = true →
    2 * Audit.Spec.Test.value ids js f + Audit.Spec.mass (Audit.Spec.Test.noise ids js) =
      48 * Audit.Spec.Test.bad ids js f
```

### 0347 · [Audit.Spec.Test.even_spectrum](../MCSPAudit/TestNoise.lean#L60)

```lean
∀ (ids : List Nat) (js : List Audit.Spec.Test.Column) (f : Audit.Packing.Signal),
  f (Audit.Spec.Test.one ids) = false → 0 ≤ Audit.Spec.Test.value ids js f
```

### 0348 · [Audit.Spec.Test.preserves_sample](../MCSPAudit/TestNoise.lean#L68)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (ids : List Nat) (js : List Audit.Spec.Test.Column),
      (∀ (j : Audit.Spec.Test.Column),
          j ∈ js →
            ∀ (p : Audit.Spec.Test.Triple × Audit.Spec.Test.Triple),
              p ∈ Audit.Spec.Test.draws → ∃ x, x ∈ Ω ∧ Audit.Spec.Test.move ids j p x ∈ Ω) →
        ∀ (u : Audit.Bits → Audit.Bits),
          u ∈ Audit.Spec.Test.noise ids js → (List.map u Ω).Perm Ω
```

### 0349 · [Audit.Spec.Test.spectrum_of_tests](../MCSPAudit/TestNoise.lean#L84)

```lean
∀ {Ω : List Audit.Bits} {ids : List Nat} {js : List Audit.Spec.Test.Column},
  Audit.Guards.Uniform Ω →
    (∀ (j : Audit.Spec.Test.Column),
        j ∈ js →
          ∀ (p : Audit.Spec.Test.Triple × Audit.Spec.Test.Triple),
            p ∈ Audit.Spec.Test.draws → ∃ x, x ∈ Ω ∧ Audit.Spec.Test.move ids j p x ∈ Ω) →
      ∀ (rest : List Audit.Packing.Signal),
        Audit.Spec.Table Ω (Audit.Spec.basis ids rest) →
          (∀ (f : Audit.Packing.Signal), f ∈ rest → Audit.Spec.Test.Linear f) →
            ∀ (D : Int),
              0 < D →
                D ≤ Audit.Spec.mass js →
                  (∀ (f : Audit.Packing.Signal),
                      f ∈ rest →
                        f (Audit.Spec.Test.one ids) = true →
                          D ≤ Audit.Spec.Test.bad ids js f) →
                    Audit.Spec.Spectrum Ω ids (Audit.Spec.Test.noise ids js) (48 * D)
```
