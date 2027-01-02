# 09 · Pole orders and rational evaluations

[Catalogue](README.md) · [Guide](../README.md) · [Start in RRFinal](../MCSPAudit/RRFinal.lean)

20 modules · 97 theorems · Draft 8

Derive dimension and zero bounds from explicit laws at a marked place.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[RRCosets](#rrcosets) · [RRCount](#rrcount) · [RRCusp](#rrcusp) · [RRDegree](#rrdegree) · [RREval](#rreval) · [RRExample](#rrexample) · [RRFinal](#rrfinal) · [RRGenus](#rrgenus) · [RRIntrinsic](#rrintrinsic) · [RRLayers](#rrlayers) · [RRLine](#rrline) · [RRLocal](#rrlocal) · [RRParts](#rrparts) · [RRPlace](#rrplace) · [RRPoly](#rrpoly) · [RRRate](#rrrate) · [RRSeparate](#rrseparate) · [RRSubring](#rrsubring) · [RRTower](#rrtower) · [RRZeros](#rrzeros)

## RRCosets

[Module](../MCSPAudit/RRCosets.lean) · 4 named theorems

### 0691 · [Audit.C8.RR.map_on](../MCSPAudit/RRCosets.lean#L6)

```lean
∀ {β R : Type} {l : List R},
  l.Nodup →
    ∀ (f : R → β),
      (∀ (x : R), x ∈ l → ∀ (y : R), y ∈ l → f x = f y → x = y) → (List.map f l).Nodup
```

### 0692 · [Audit.C8.RR.cosets](../MCSPAudit/RRCosets.lean#L21)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (l : List R),
  l.Nodup →
    ∀ (tag : R → Audit.C8.Inner.Symbol) (u : Audit.C8.Inner.Symbol → R),
      (∀ (x : R), x ∈ l → ∀ (c : Audit.C8.Inner.Symbol), tag (A.plus x (u c)) = c) →
        ∃ r,
          r.Nodup ∧
            r.length = l.length * 512 ∧
              ∀ (z : R), z ∈ r ↔ ∃ x, x ∈ l ∧ ∃ c, A.plus x (u c) = z
```

### 0693 · [Audit.C8.RR.gap_le](../MCSPAudit/RRCosets.lean#L58)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (n : Nat), Audit.C8.RR.gaps A n ≤ n
```

### 0694 · [Audit.C8.RR.gap_mono](../MCSPAudit/RRCosets.lean#L63)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {a b : Nat},
  a ≤ b → Audit.C8.RR.gaps A a ≤ Audit.C8.RR.gaps A b
```

## RRCount

[Module](../MCSPAudit/RRCount.lean) · 3 named theorems

### 0695 · [Audit.C8.RR.enumerate](../MCSPAudit/RRCount.lean#L10)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (n : Nat), ∃ l, Audit.C8.RR.EnumL A n l
```

### 0696 · [Audit.C8.RR.rr_bound](../MCSPAudit/RRCount.lean#L59)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {a g : Nat},
  Audit.C8.RR.gaps A a ≤ g →
    ∃ l,
      l.Nodup ∧ (∀ (f : R), f ∈ l ↔ Audit.C8.RR.InL A a f) ∧ 2 ^ (9 * (a + 1 - g)) ≤ l.length
```

### 0697 · [Audit.C8.RR.upper](../MCSPAudit/RRCount.lean#L67)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {n a : Nat} {l r : List R},
  Audit.C8.RR.EnumL A n l → Audit.C8.RR.EnumL A (n + a) r → r.length ≤ l.length * 512 ^ a
```

## RRCusp

[Module](../MCSPAudit/RRCusp.lean) · 6 named theorems

### 0698 · [Audit.C8.RR.Line.square_inj](../MCSPAudit/RRCusp.lean#L12)

```lean
∀ {x y : Audit.C8.Inner.Symbol}, Audit.C8.F512.mul x x = Audit.C8.F512.mul y y → x = y
```

### 0699 · [Audit.C8.RR.Line.cusp_closed](../MCSPAudit/RRCusp.lean#L19)

```lean
Audit.C8.RR.Closed Audit.C8.RR.Line.line Audit.C8.RR.Line.cuspMember
```

### 0700 · [Audit.C8.RR.Line.first_gap](../MCSPAudit/RRCusp.lean#L40)

```lean
¬Audit.C8.RR.occurs Audit.C8.RR.Line.cusp 1
```

### 0701 · [Audit.C8.RR.Line.only_gap](../MCSPAudit/RRCusp.lean#L45)

```lean
∀ (n : Nat), Audit.C8.RR.gaps Audit.C8.RR.Line.cusp (n + 1) = 1
```

### 0702 · [Audit.C8.RR.Line.cusp_count](../MCSPAudit/RRCusp.lean#L53)

```lean
∀ (n : Nat), ∃ l, Audit.C8.RR.EnumL Audit.C8.RR.Line.cusp (n + 1) l ∧ l.length = 512 ^ (n + 1)
```

### 0703 · [Audit.C8.RR.Line.cusp_tower](../MCSPAudit/RRCusp.lean#L58)

```lean
Audit.C8.Inner.FilteredTower (fun x => 513) (fun x => 1) Audit.C8.F512.mul
```

## RRDegree

[Module](../MCSPAudit/RRDegree.lean) · 10 named theorems

### 0704 · [Audit.C8.RR.Line.valid](../MCSPAudit/RRDegree.lean#L10)

```lean
∀ (x : Audit.C8.RR.Line.Poly), Audit.C8.RR.Line.Bound x.val (Audit.C8.RR.Line.deg x)
```

### 0705 · [Audit.C8.RR.Line.least](../MCSPAudit/RRDegree.lean#L11)

```lean
∀ (x : Audit.C8.RR.Line.Poly) {n : Nat},
  Audit.C8.RR.Line.Bound x.val n → Audit.C8.RR.Line.deg x ≤ n
```

### 0706 · [Audit.C8.RR.Line.deg_const](../MCSPAudit/RRDegree.lean#L19)

```lean
∀ (c : Audit.C8.Inner.Symbol), Audit.C8.RR.Line.deg (Audit.C8.RR.Line.K c) = 0
```

### 0707 · [Audit.C8.RR.Line.lead](../MCSPAudit/RRDegree.lean#L22)

```lean
∀ (x : Audit.C8.RR.Line.Poly),
  x.val (Audit.C8.RR.Line.deg x) = Audit.C8.nilV → x = Audit.C8.RR.Line.K Audit.C8.nilV
```

### 0708 · [Audit.C8.RR.Line.deg_exact](../MCSPAudit/RRDegree.lean#L35)

```lean
∀ {x : Audit.C8.RR.Line.Poly} {a : Nat},
  Audit.C8.RR.Line.Bound x.val a → x.val a ≠ Audit.C8.nilV → Audit.C8.RR.Line.deg x = a
```

### 0709 · [Audit.C8.RR.Line.nz_product](../MCSPAudit/RRDegree.lean#L41)

```lean
∀ (x y : Audit.C8.RR.Line.Poly),
  x ≠ Audit.C8.RR.Line.K Audit.C8.nilV →
    y ≠ Audit.C8.RR.Line.K Audit.C8.nilV →
      (Audit.C8.RR.Line.timesP x y).val (Audit.C8.RR.Line.deg x + Audit.C8.RR.Line.deg y) ≠
        Audit.C8.nilV
```

### 0710 · [Audit.C8.RR.Line.zero_val](../MCSPAudit/RRDegree.lean#L47)

```lean
∀ (n : Nat), (Audit.C8.RR.Line.K Audit.C8.nilV).val n = Audit.C8.nilV
```

### 0711 · [Audit.C8.RR.Line.cancelP](../MCSPAudit/RRDegree.lean#L49)

```lean
∀ (x y : Audit.C8.RR.Line.Poly),
  Audit.C8.RR.Line.plusP x y = Audit.C8.RR.Line.K Audit.C8.nilV ↔ x = y
```

### 0712 · [Audit.C8.RR.Line.domainP](../MCSPAudit/RRDegree.lean#L58)

```lean
∀ (f x y : Audit.C8.RR.Line.Poly),
  f ≠ Audit.C8.RR.Line.K Audit.C8.nilV →
    Audit.C8.RR.Line.timesP f x = Audit.C8.RR.Line.timesP f y → x = y
```

### 0713 · [Audit.C8.RR.Line.evaluate](../MCSPAudit/RRDegree.lean#L69)

```lean
∀ {x : Audit.C8.RR.Line.Poly} {a : Nat},
  Audit.C8.RR.Line.Bound x.val a →
    ∀ (t : Audit.C8.Inner.Symbol), Audit.C8.RR.Line.evP x t = Audit.C8.RR.Line.value x.val t a
```

## RREval

[Module](../MCSPAudit/RREval.lean) · 6 named theorems

### 0714 · [Audit.C8.RR.Line.value_const](../MCSPAudit/RREval.lean#L13)

```lean
∀ {x : Audit.C8.RR.Line.Seq},
  Audit.C8.RR.Line.Bound x 0 →
    ∀ (t : Audit.C8.Inner.Symbol) (n : Nat), Audit.C8.RR.Line.value x t n = x 0
```

### 0715 · [Audit.C8.RR.Line.stable](../MCSPAudit/RREval.lean#L21)

```lean
∀ {x : Audit.C8.RR.Line.Seq} {a b : Nat},
  Audit.C8.RR.Line.Bound x a →
    ∀ (t : Audit.C8.Inner.Symbol),
      a ≤ b → Audit.C8.RR.Line.value x t b = Audit.C8.RR.Line.value x t a
```

### 0716 · [Audit.C8.RR.Line.value_sum](../MCSPAudit/RREval.lean#L30)

```lean
∀ (x y : Audit.C8.RR.Line.Seq) (t : Audit.C8.Inner.Symbol) (n : Nat),
  Audit.C8.RR.Line.value (Audit.C8.RR.Line.sum x y) t n =
    Audit.C8.add (Audit.C8.RR.Line.value x t n) (Audit.C8.RR.Line.value y t n)
```

### 0717 · [Audit.C8.RR.Line.value_smul](../MCSPAudit/RREval.lean#L41)

```lean
∀ (c : Audit.C8.Inner.Symbol) (x : Audit.C8.RR.Line.Seq) (t : Audit.C8.Inner.Symbol)
  (n : Nat),
  Audit.C8.RR.Line.value (Audit.C8.RR.Line.smul c x) t n =
    Audit.C8.F512.mul c (Audit.C8.RR.Line.value x t n)
```

### 0718 · [Audit.C8.RR.Line.conv_step](../MCSPAudit/RREval.lean#L49)

```lean
∀ (x y : Audit.C8.RR.Line.Seq),
  Audit.C8.RR.Line.conv x y =
    Audit.C8.RR.Line.sum (Audit.C8.RR.Line.smul (x 0) y)
      (Audit.C8.RR.Line.shiftP (Audit.C8.RR.Line.conv (Audit.C8.RR.Line.tail x) y))
```

### 0719 · [Audit.C8.RR.Line.value_conv](../MCSPAudit/RREval.lean#L56)

```lean
∀ {x y : Audit.C8.RR.Line.Seq} {a b : Nat},
  Audit.C8.RR.Line.Bound x a →
    Audit.C8.RR.Line.Bound y b →
      ∀ (t : Audit.C8.Inner.Symbol),
        Audit.C8.RR.Line.value (Audit.C8.RR.Line.conv x y) t (a + b) =
          Audit.C8.F512.mul (Audit.C8.RR.Line.value x t a) (Audit.C8.RR.Line.value y t b)
```

## RRExample

[Module](../MCSPAudit/RRExample.lean) · 4 named theorems

### 0720 · [Audit.C8.RR.Line.line_code](../MCSPAudit/RRExample.lean#L10)

```lean
∀ (a : Nat),
  17 * a < 512 →
    ∃ δ B E,
      B.pts.length = 23040 ∧
        Audit.C8.Apart B.pts (Audit.C8.image E) (512 - 17 * a) ∧
          Audit.C8.Cost E (23040 * (9 * (a + 1)))
```

### 0721 · [Audit.C8.RR.Line.fixed_code](../MCSPAudit/RRExample.lean#L23)

```lean
∃ δ B E, B.pts.length = 23040 ∧ Audit.C8.Fast 153 1 76 96 B E 240
```

### 0722 · [Audit.C8.RR.Line.line_spectrum](../MCSPAudit/RRExample.lean#L33)

```lean
∃ δ B E,
  B.pts.length = 23040 ∧
    Audit.C8.Fast 153 1 76 96 B E 240 ∧
      ∀ (v : Fin 153 → Audit.Spec.Test.Column) (ids : Audit.Row) (inputs Ω : List Audit.Bits),
        Audit.C8.Ready ids inputs (Audit.C8.finGrid 153) v →
          Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
            Audit.Spec.Spectrum Ω ids (Audit.Spec.Test.noise ids (Audit.C8.columns B E v))
                11520 ∧
              ∀ (u : Audit.Packing.Signal),
                have ns := Audit.Spec.Test.noise ids (Audit.C8.columns B E v);
                3 * Audit.Spec.mass ns *
                    (Audit.Spec.mass Ω ^ 2 - Audit.Spec.energy ids (Audit.Spec.coef Ω u)) ≤
                  384 *
                    (Audit.Spec.mass ns * Audit.Spec.mass Ω ^ 2 +
                      2 * Audit.Spec.mass Ω * Audit.Spec.corr Ω ns u)
```

### 0723 · [Audit.C8.RR.Line.line_tensor](../MCSPAudit/RRExample.lean#L45)

```lean
∀ {m h : Nat},
  1 ≤ h →
    m ≤ 153 ^ h →
      ∃ δ B E,
        B.pts.length = 23040 ^ h ∧
          Audit.C8.Apart B.pts (Audit.C8.image E) (240 ^ h) ∧
            Audit.C8.Cost E (h * 153 * 23040 ^ h)
```

## RRFinal

[Module](../MCSPAudit/RRFinal.lean) · 3 named theorems

### 0724 · [Audit.C8.RR.linear283](../MCSPAudit/RRFinal.lean#L7)

```lean
∀ {P g : Nat → Nat} {d₀ : Nat},
  Audit.C8.Asymptotic P g d₀ → Audit.C8.Proposition15 P g → ∃ K, Audit.C8.LinearLength K 283
```

### 0725 · [Audit.C8.RR.arithmetic_limit](../MCSPAudit/RRFinal.lean#L32)

```lean
∀ {L a g : Nat}, 0 < L → 23 * L ≤ 465 * g → g ≤ a → 282 * (L - 17 * a) < 45 * L
```

### 0726 · [Audit.C8.RR.improved](../MCSPAudit/RRFinal.lean#L35)

```lean
∀ {P g : Nat → Nat} {d₀ : Nat},
  Audit.C8.Asymptotic P g d₀ →
    Audit.C8.RR.Curves P g →
      ∃ K,
        ∀ (m h : Nat),
          1 ≤ m →
            1 ≤ h →
              ∃ β B E d s,
                Audit.C8.Fast m h K 283 B E d ∧
                  Audit.C8.Cost E s ∧
                    s ^ h ≤ (2 * h * (2 * K) ^ h) ^ h * m ^ (h + 1) ∧
                      ∀ (v : Fin m → Audit.Spec.Test.Column) (ids : Audit.Row)
                        (inputs Ω : List Audit.Bits),
                        Audit.C8.Ready ids inputs (Audit.C8.finGrid m) v →
                          Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
                            Audit.Spec.Test.Data Ω ids (Audit.C8.columns B E v) ↑d ∧
                              Audit.Spec.Spectrum Ω ids
                                  (Audit.Spec.Test.noise ids (Audit.C8.columns B E v))
                                  (48 * ↑d) ∧
                                ∀ (u : Audit.Packing.Signal),
                                  have ns :=
                                    Audit.Spec.Test.noise ids (Audit.C8.columns B E v);
                                  3 * Audit.Spec.mass ns *
                                      (Audit.Spec.mass Ω ^ 2 -
                                        Audit.Spec.energy ids (Audit.Spec.coef Ω u)) ≤
                                    4 * ↑(283 ^ h) *
                                      (Audit.Spec.mass ns * Audit.Spec.mass Ω ^ 2 +
                                        2 * Audit.Spec.mass Ω * Audit.Spec.corr Ω ns u)
```

## RRGenus

[Module](../MCSPAudit/RRGenus.lean) · 3 named theorems

### 0727 · [Audit.C8.RR.split_top](../MCSPAudit/RRGenus.lean#L10)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (n : Nat) (c : Audit.C8.Inner.Symbol),
  ∃ f d,
    Audit.C8.RR.InL A (n + 1) f ∧
      (Audit.C8.RR.occurs A (n + 1) → d = Audit.C8.nilV) ∧ A.cf f (n + 1) = Audit.C8.add c d
```

### 0728 · [Audit.C8.RR.normalize](../MCSPAudit/RRGenus.lean#L19)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {n : Nat} (x : Audit.C8.RR.Part),
  Audit.C8.RR.bounded n x → ∃ y, Audit.C8.RR.normal A n y ∧ Audit.C8.RR.equivalent A x y
```

### 0729 · [Audit.C8.RR.gap_bound](../MCSPAudit/RRGenus.lean#L55)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {g : Nat},
  Audit.C8.RR.ObstructionBound A g → ∀ (n : Nat), Audit.C8.RR.gaps A n ≤ g
```

## RRIntrinsic

[Module](../MCSPAudit/RRIntrinsic.lean) · 5 named theorems

### 0730 · [Audit.C8.RR.late_iff](../MCSPAudit/RRIntrinsic.lean#L14)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (g : Nat),
  Audit.C8.RR.Late A g ↔ ∀ (n : Nat), Audit.C8.RR.gaps A n ≤ g
```

### 0731 · [Audit.C8.RR.rr_identity](../MCSPAudit/RRIntrinsic.lean#L34)

```lean
∀ {β R : Type} {A : Audit.C8.RR.Pointed β R} {g : Nat},
  (∀ (b : Nat),
      ∃ a r t,
        b ≤ a ∧
          r + g = a + 1 + t ∧
            ∃ s, s.Nodup ∧ (∀ (f : R), f ∈ s → Audit.C8.RR.InL A a f) ∧ s.length = 512 ^ r) →
    ∀ (n : Nat), Audit.C8.RR.gaps A n ≤ g
```

### 0732 · [Audit.C8.RR.at_defect](../MCSPAudit/RRIntrinsic.lean#L54)

```lean
∀ (F : Audit.C8.RR.Family),
  Audit.C8.Inner.FilteredTower (Audit.C8.RR.points F) (Audit.C8.RR.defect F) Audit.C8.F512.mul
```

### 0733 · [Audit.C8.RR.at_genus](../MCSPAudit/RRIntrinsic.lean#L58)

```lean
∀ (F : Audit.C8.RR.Family) {g : Nat → Nat},
  (∀ (i : Nat), Audit.C8.RR.Late (F.data i) (g i)) →
    Audit.C8.Inner.FilteredTower (Audit.C8.RR.points F) g Audit.C8.F512.mul
```

### 0734 · [Audit.C8.RR.intrinsic_spectrum](../MCSPAudit/RRIntrinsic.lean#L63)

```lean
∀ (F : Audit.C8.RR.Family) {d₀ : Nat},
  Audit.C8.Asymptotic (Audit.C8.RR.points F) (Audit.C8.RR.defect F) d₀ →
    ∃ K,
      ∀ (m h : Nat),
        1 ≤ m →
          1 ≤ h →
            ∃ β B E d s,
              Audit.C8.Fast m h K 810 B E d ∧
                Audit.C8.Cost E s ∧
                  s ^ h ≤ (2 * h * (2 * K) ^ h) ^ h * m ^ (h + 1) ∧
                    ∀ (v : Fin m → Audit.Spec.Test.Column) (ids : Audit.Row)
                      (inputs Ω : List Audit.Bits),
                      Audit.C8.Ready ids inputs (Audit.C8.finGrid m) v →
                        Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
                          Audit.Spec.Test.Data Ω ids (Audit.C8.columns B E v) ↑d ∧
                            Audit.Spec.Spectrum Ω ids
                                (Audit.Spec.Test.noise ids (Audit.C8.columns B E v))
                                (48 * ↑d) ∧
                              ∀ (u : Audit.Packing.Signal),
                                have ns := Audit.Spec.Test.noise ids (Audit.C8.columns B E v);
                                3 * Audit.Spec.mass ns *
                                    (Audit.Spec.mass Ω ^ 2 -
                                      Audit.Spec.energy ids (Audit.Spec.coef Ω u)) ≤
                                  4 * ↑(810 ^ h) *
                                    (Audit.Spec.mass ns * Audit.Spec.mass Ω ^ 2 +
                                      2 * Audit.Spec.mass Ω * Audit.Spec.corr Ω ns u)
```

## RRLayers

[Module](../MCSPAudit/RRLayers.lean) · 7 named theorems

### 0735 · [Audit.C8.RR.ev_zero](../MCSPAudit/RRLayers.lean#L11)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R),
  Audit.C8.RR.evalWord A (A.con Audit.C8.nilV) = Audit.C8.nilV
```

### 0736 · [Audit.C8.RR.ev_plus](../MCSPAudit/RRLayers.lean#L14)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (f h : R),
  Audit.C8.RR.evalWord A (A.plus f h) =
    Audit.C8.add (Audit.C8.RR.evalWord A f) (Audit.C8.RR.evalWord A h)
```

### 0737 · [Audit.C8.RR.ev_times](../MCSPAudit/RRLayers.lean#L17)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (f h : R),
  Audit.C8.RR.evalWord A (A.times f h) =
    Audit.C8.Inner.twist Audit.C8.F512.mul (Audit.C8.RR.evalWord A f)
      (Audit.C8.RR.evalWord A h)
```

### 0738 · [Audit.C8.RR.ev_space](../MCSPAudit/RRLayers.lean#L21)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (n : Nat),
  Audit.C8.Space (Audit.C8.RR.evaluated A n)
```

### 0739 · [Audit.C8.RR.weight](../MCSPAudit/RRLayers.lean#L26)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (B : Audit.C8.Grid β) {n : Nat} {f : R},
  Audit.C8.RR.InL A n f →
    f ≠ A.con Audit.C8.nilV →
      B.pts.length - n ≤ List.countP (Audit.C8.Inner.nz (Audit.C8.RR.evalWord A f)) B.pts
```

### 0740 · [Audit.C8.RR.injective](../MCSPAudit/RRLayers.lean#L44)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (B : Audit.C8.Grid β) {n : Nat},
  n < B.pts.length →
    ∀ {f h : R},
      Audit.C8.RR.InL A n f →
        Audit.C8.RR.InL A n h → Audit.C8.RR.evalWord A f = Audit.C8.RR.evalWord A h → f = h
```

### 0741 · [Audit.C8.RR.ev_many](../MCSPAudit/RRLayers.lean#L54)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (B : Audit.C8.Grid β) {n g : Nat},
  Audit.C8.RR.gaps A n ≤ g →
    n < B.pts.length → Audit.C8.Dim (Audit.C8.RR.evaluated A n) (9 * (n + 1 - g))
```

## RRLine

[Module](../MCSPAudit/RRLine.lean) · 6 named theorems

### 0742 · [Audit.C8.RR.Line.degree_mono](../MCSPAudit/RRLine.lean#L11)

```lean
∀ (k : Nat), Audit.C8.RR.Line.deg (Audit.C8.RR.Line.monoP k) = k
```

### 0743 · [Audit.C8.RR.Line.coordinate](../MCSPAudit/RRLine.lean#L16)

```lean
∀ (t : Audit.C8.Inner.Symbol), Audit.C8.RR.Line.evP (Audit.C8.RR.Line.monoP 1) t = t
```

### 0744 · [Audit.C8.RR.Line.absorb](../MCSPAudit/RRLine.lean#L21)

```lean
∀ (f : Audit.C8.RR.Line.Poly),
  Audit.C8.RR.Line.timesP f (Audit.C8.RR.Line.K Audit.C8.nilV) =
      Audit.C8.RR.Line.K Audit.C8.nilV ∧
    Audit.C8.RR.Line.timesP (Audit.C8.RR.Line.K Audit.C8.nilV) f =
      Audit.C8.RR.Line.K Audit.C8.nilV
```

### 0745 · [Audit.C8.RR.Line.no_obstructions](../MCSPAudit/RRLine.lean#L73)

```lean
Audit.C8.RR.ObstructionBound Audit.C8.RR.Line.line 0
```

### 0746 · [Audit.C8.RR.Line.projective_line](../MCSPAudit/RRLine.lean#L80)

```lean
Audit.C8.RR.Curves (fun x => 513) fun x => 0
```

### 0747 · [Audit.C8.RR.Line.unconditional](../MCSPAudit/RRLine.lean#L85)

```lean
Audit.C8.Inner.FilteredTower (fun x => 513) (fun x => 0) Audit.C8.F512.mul
```

## RRLocal

[Module](../MCSPAudit/RRLocal.lean) · 5 named theorems

### 0748 · [Audit.C8.RR.one_degree](../MCSPAudit/RRLocal.lean#L7)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (B : Audit.C8.Grid β) {n a : Nat},
  17 * a < B.pts.length →
    n ≤ 9 * (a + 1 - Audit.C8.RR.gaps A a) →
      ∃ δ T E,
        T.pts.length = 45 * B.pts.length ∧
          Audit.C8.Apart T.pts (Audit.C8.image E) (B.pts.length - 17 * a)
```

### 0749 · [Audit.C8.RR.supply_linear](../MCSPAudit/RRLocal.lean#L30)

```lean
∀ {F : Audit.C8.RR.Family} {K M : Nat}, Audit.C8.RR.Supply F K M → Audit.C8.LinearLength K M
```

### 0750 · [Audit.C8.RR.local_le](../MCSPAudit/RRLocal.lean#L39)

```lean
∀ (F : Audit.C8.RR.Family) (i : Nat), Audit.C8.RR.localGaps F i ≤ Audit.C8.RR.defect F i
```

### 0751 · [Audit.C8.RR.tower_supply](../MCSPAudit/RRLocal.lean#L42)

```lean
∀ (F : Audit.C8.RR.Family) {d₀ : Nat},
  Audit.C8.Tower (Audit.C8.RR.points F) (Audit.C8.RR.localGaps F) d₀ →
    Audit.C8.RR.Supply F (45 * (Audit.C8.RR.points F 0 + 20 * d₀)) 810
```

### 0752 · [Audit.C8.RR.local_spectrum](../MCSPAudit/RRLocal.lean#L50)

```lean
∀ {F : Audit.C8.RR.Family} {K M : Nat},
  Audit.C8.RR.Supply F K M →
    ∀ (m h : Nat),
      1 ≤ m →
        1 ≤ h →
          ∃ β B E d s,
            Audit.C8.Fast m h K M B E d ∧
              Audit.C8.Cost E s ∧
                s ^ h ≤ (2 * h * (2 * K) ^ h) ^ h * m ^ (h + 1) ∧
                  ∀ (v : Fin m → Audit.Spec.Test.Column) (ids : Audit.Row)
                    (inputs Ω : List Audit.Bits),
                    Audit.C8.Ready ids inputs (Audit.C8.finGrid m) v →
                      Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
                        Audit.Spec.Test.Data Ω ids (Audit.C8.columns B E v) ↑d ∧
                          Audit.Spec.Spectrum Ω ids
                              (Audit.Spec.Test.noise ids (Audit.C8.columns B E v)) (48 * ↑d) ∧
                            ∀ (u : Audit.Packing.Signal),
                              have ns := Audit.Spec.Test.noise ids (Audit.C8.columns B E v);
                              3 * Audit.Spec.mass ns *
                                  (Audit.Spec.mass Ω ^ 2 -
                                    Audit.Spec.energy ids (Audit.Spec.coef Ω u)) ≤
                                4 * ↑(M ^ h) *
                                  (Audit.Spec.mass ns * Audit.Spec.mass Ω ^ 2 +
                                    2 * Audit.Spec.mass Ω * Audit.Spec.corr Ω ns u)
```

## RRParts

[Module](../MCSPAudit/RRParts.lean) · 3 named theorems

### 0753 · [Audit.C8.RR.add_eq](../MCSPAudit/RRParts.lean#L18)

```lean
∀ {a b : Audit.C8.Inner.Symbol}, Audit.C8.add a b = Audit.C8.nilV → a = b
```

### 0754 · [Audit.C8.RR.unique](../MCSPAudit/RRParts.lean#L23)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {n m : Nat} {x y : Audit.C8.RR.Part},
  Audit.C8.RR.normal A n x → Audit.C8.RR.normal A m y → Audit.C8.RR.equivalent A x y → x = y
```

### 0755 · [Audit.C8.RR.normals](../MCSPAudit/RRParts.lean#L39)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (n : Nat),
  ∃ l,
    l.Nodup ∧
      (∀ (x : Audit.C8.RR.Part), x ∈ l → Audit.C8.RR.normal A n x) ∧
        l.length = 512 ^ Audit.C8.RR.gaps A n
```

## RRPlace

[Module](../MCSPAudit/RRPlace.lean) · 7 named theorems

### 0756 · [Audit.C8.RR.prod_bound](../MCSPAudit/RRPlace.lean#L39)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (f h : R),
  A.pole (A.times f h) ≤ A.pole f + A.pole h
```

### 0757 · [Audit.C8.RR.product](../MCSPAudit/RRPlace.lean#L46)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {a b : Nat} {x y : R},
  Audit.C8.RR.InL A a x → Audit.C8.RR.InL A b y → Audit.C8.RR.InL A (a + b) (A.times x y)
```

### 0758 · [Audit.C8.RR.plus_bound](../MCSPAudit/RRPlace.lean#L50)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {a : Nat} {x y : R},
  Audit.C8.RR.InL A a x → Audit.C8.RR.InL A a y → Audit.C8.RR.InL A a (A.plus x y)
```

### 0759 · [Audit.C8.RR.scalar](../MCSPAudit/RRPlace.lean#L60)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (c : Audit.C8.Inner.Symbol) {f : R} {n : Nat},
  Audit.C8.RR.InL A n f → Audit.C8.RR.InL A n (A.times (A.con c) f)
```

### 0760 · [Audit.C8.RR.lower](../MCSPAudit/RRPlace.lean#L65)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {n : Nat} {f : R},
  Audit.C8.RR.InL A (n + 1) f → A.cf f (n + 1) = Audit.C8.nilV → Audit.C8.RR.InL A n f
```

### 0761 · [Audit.C8.RR.constants](../MCSPAudit/RRPlace.lean#L73)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {f : R},
  Audit.C8.RR.InL A 0 f → f = A.con (A.cf f 0)
```

### 0762 · [Audit.C8.RR.monic](../MCSPAudit/RRPlace.lean#L79)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {n : Nat},
  Audit.C8.RR.occurs A (n + 1) →
    ∃ f, Audit.C8.RR.InL A (n + 1) f ∧ A.cf f (n + 1) = Audit.C8.F512.one
```

## RRPoly

[Module](../MCSPAudit/RRPoly.lean) · 11 named theorems

### 0763 · [Audit.C8.RR.Line.tail_bd](../MCSPAudit/RRPoly.lean#L24)

```lean
∀ {x : Audit.C8.RR.Line.Seq} {a : Nat},
  Audit.C8.RR.Line.Bound x (a + 1) → Audit.C8.RR.Line.Bound (Audit.C8.RR.Line.tail x) a
```

### 0764 · [Audit.C8.RR.Line.constant_bd](../MCSPAudit/RRPoly.lean#L26)

```lean
∀ (c : Audit.C8.Inner.Symbol), Audit.C8.RR.Line.Bound (Audit.C8.RR.Line.constP c) 0
```

### 0765 · [Audit.C8.RR.Line.sum_bd](../MCSPAudit/RRPoly.lean#L30)

```lean
∀ {x y : Audit.C8.RR.Line.Seq} {a b : Nat},
  Audit.C8.RR.Line.Bound x a →
    Audit.C8.RR.Line.Bound y b → Audit.C8.RR.Line.Bound (Audit.C8.RR.Line.sum x y) (max a b)
```

### 0766 · [Audit.C8.RR.Line.right_zero](../MCSPAudit/RRPoly.lean#L33)

```lean
∀ (u : Audit.C8.Inner.Symbol), Audit.C8.F512.mul u Audit.C8.nilV = Audit.C8.nilV
```

### 0767 · [Audit.C8.RR.Line.left_zero](../MCSPAudit/RRPoly.lean#L34)

```lean
∀ (u : Audit.C8.Inner.Symbol), Audit.C8.add Audit.C8.nilV u = u
```

### 0768 · [Audit.C8.RR.Line.right_add](../MCSPAudit/RRPoly.lean#L35)

```lean
∀ (u v w : Audit.C8.Inner.Symbol),
  Audit.C8.F512.mul u (Audit.C8.add v w) =
    Audit.C8.add (Audit.C8.F512.mul u v) (Audit.C8.F512.mul u w)
```

### 0769 · [Audit.C8.RR.Line.const_conv](../MCSPAudit/RRPoly.lean#L38)

```lean
∀ {x : Audit.C8.RR.Line.Seq},
  Audit.C8.RR.Line.Bound x 0 →
    ∀ (y : Audit.C8.RR.Line.Seq), Audit.C8.RR.Line.conv x y = Audit.C8.RR.Line.smul (x 0) y
```

### 0770 · [Audit.C8.RR.Line.conv_bd](../MCSPAudit/RRPoly.lean#L47)

```lean
∀ {x y : Audit.C8.RR.Line.Seq} {a b : Nat},
  Audit.C8.RR.Line.Bound x a →
    Audit.C8.RR.Line.Bound y b → Audit.C8.RR.Line.Bound (Audit.C8.RR.Line.conv x y) (a + b)
```

### 0771 · [Audit.C8.RR.Line.conv_top](../MCSPAudit/RRPoly.lean#L59)

```lean
∀ {x y : Audit.C8.RR.Line.Seq} {a b : Nat},
  Audit.C8.RR.Line.Bound x a →
    Audit.C8.RR.Line.Bound y b →
      Audit.C8.RR.Line.conv x y (a + b) = Audit.C8.F512.mul (x a) (y b)
```

### 0772 · [Audit.C8.RR.Line.conv_sum](../MCSPAudit/RRPoly.lean#L67)

```lean
∀ (x y z : Audit.C8.RR.Line.Seq),
  Audit.C8.RR.Line.conv x (Audit.C8.RR.Line.sum y z) =
    Audit.C8.RR.Line.sum (Audit.C8.RR.Line.conv x y) (Audit.C8.RR.Line.conv x z)
```

### 0773 · [Audit.C8.RR.Line.mul_ne](../MCSPAudit/RRPoly.lean#L77)

```lean
∀ {u v : Audit.C8.Inner.Symbol},
  u ≠ Audit.C8.nilV → v ≠ Audit.C8.nilV → Audit.C8.F512.mul u v ≠ Audit.C8.nilV
```

## RRRate

[Module](../MCSPAudit/RRRate.lean) · 6 named theorems

### 0774 · [Audit.C8.RR.ratios](../MCSPAudit/RRRate.lean#L7)

```lean
748 * 23 < 37 * 465 ∧ 283 * 37 < 14 * 748 ∧ 283 * 74 ≥ 45 * 465 ∧ 282 * 74 < 45 * 465
```

### 0775 · [Audit.C8.RR.constants283](../MCSPAudit/RRRate.lean#L10)

```lean
∀ (L g n : Nat),
  1 ≤ n →
    34000 * n ≤ L →
      748 * g ≤ 37 * (L + 1) →
        have a := 14 * L / 283;
        17 * a < L ∧ n ≤ 9 * (a + 1 - g) ∧ n ≤ 45 * L ∧ 45 * L ≤ 283 * (L - 17 * a)
```

### 0776 · [Audit.C8.RR.choose_level](../MCSPAudit/RRRate.lean#L19)

```lean
∀ {P g : Nat → Nat} {d₀ : Nat},
  Audit.C8.Asymptotic P g d₀ →
    ∃ C,
      ∀ (n : Nat), 1 ≤ n → ∃ i, 34000 * n ≤ P i - 1 ∧ P i - 1 ≤ C * n ∧ 748 * g i ≤ 37 * P i
```

### 0777 · [Audit.C8.RR.used_le](../MCSPAudit/RRRate.lean#L49)

```lean
∀ (F : Audit.C8.RR.Family) (i : Nat), Audit.C8.RR.used F i ≤ Audit.C8.RR.localGaps F i
```

### 0778 · [Audit.C8.RR.supply283](../MCSPAudit/RRRate.lean#L52)

```lean
∀ {g : Nat → Nat} {d₀ : Nat} (F : Audit.C8.RR.Family),
  Audit.C8.Asymptotic (Audit.C8.RR.points F) g d₀ →
    (∀ (i : Nat), Audit.C8.RR.used F i ≤ g i) → ∃ K, Audit.C8.RR.Supply F K 283
```

### 0779 · [Audit.C8.RR.spectrum283](../MCSPAudit/RRRate.lean#L63)

```lean
∀ {g : Nat → Nat} {d₀ : Nat} (F : Audit.C8.RR.Family),
  Audit.C8.Asymptotic (Audit.C8.RR.points F) g d₀ →
    (∀ (i : Nat), Audit.C8.RR.used F i ≤ g i) →
      ∃ K,
        ∀ (m h : Nat),
          1 ≤ m →
            1 ≤ h →
              ∃ β B E d s,
                Audit.C8.Fast m h K 283 B E d ∧
                  Audit.C8.Cost E s ∧
                    s ^ h ≤ (2 * h * (2 * K) ^ h) ^ h * m ^ (h + 1) ∧
                      ∀ (v : Fin m → Audit.Spec.Test.Column) (ids : Audit.Row)
                        (inputs Ω : List Audit.Bits),
                        Audit.C8.Ready ids inputs (Audit.C8.finGrid m) v →
                          Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
                            Audit.Spec.Test.Data Ω ids (Audit.C8.columns B E v) ↑d ∧
                              Audit.Spec.Spectrum Ω ids
                                  (Audit.Spec.Test.noise ids (Audit.C8.columns B E v))
                                  (48 * ↑d) ∧
                                ∀ (u : Audit.Packing.Signal),
                                  have ns :=
                                    Audit.Spec.Test.noise ids (Audit.C8.columns B E v);
                                  3 * Audit.Spec.mass ns *
                                      (Audit.Spec.mass Ω ^ 2 -
                                        Audit.Spec.energy ids (Audit.Spec.coef Ω u)) ≤
                                    4 * ↑(283 ^ h) *
                                      (Audit.Spec.mass ns * Audit.Spec.mass Ω ^ 2 +
                                        2 * Audit.Spec.mass Ω * Audit.Spec.corr Ω ns u)
```

## RRSeparate

[Module](../MCSPAudit/RRSeparate.lean) · 3 named theorems

### 0780 · [Audit.C8.RR.sep](../MCSPAudit/RRSeparate.lean#L8)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {i j : β},
  i ≠ j → ∃ f, A.ev f i = Audit.C8.F512.one ∧ A.ev f j = Audit.C8.nilV
```

### 0781 · [Audit.C8.RR.indicator](../MCSPAudit/RRSeparate.lean#L26)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (i : β) (l : List β),
  ∃ f, A.ev f i = Audit.C8.F512.one ∧ ∀ (j : β), j ∈ l → i ≠ j → A.ev f j = Audit.C8.nilV
```

### 0782 · [Audit.C8.RR.finite_sep](../MCSPAudit/RRSeparate.lean#L46)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (l : List β), ∃ n, Audit.C8.RR.Separates A l n
```

## RRSubring

[Module](../MCSPAudit/RRSubring.lean) · 0 named theorems

This module supplies definitions used in other modules.

## RRTower

[Module](../MCSPAudit/RRTower.lean) · 3 named theorems

### 0783 · [Audit.C8.RR.filtered](../MCSPAudit/RRTower.lean#L15)

```lean
∀ {P g : Nat → Nat},
  Audit.C8.RR.Curves P g → Audit.C8.Inner.FilteredTower P g Audit.C8.F512.mul
```

### 0784 · [Audit.C8.RR.binary](../MCSPAudit/RRTower.lean#L20)

```lean
∀ {P g : Nat → Nat}, Audit.C8.RR.Curves P g → Audit.C8.Proposition15 P g
```

### 0785 · [Audit.C8.RR.tower_to_spectrum](../MCSPAudit/RRTower.lean#L23)

```lean
∀ {P g : Nat → Nat} {d₀ : Nat},
  Audit.C8.Asymptotic P g d₀ →
    Audit.C8.RR.Curves P g →
      ∃ K,
        ∀ (m h : Nat),
          1 ≤ m →
            1 ≤ h →
              ∃ β B E d s,
                Audit.C8.Fast m h K 810 B E d ∧
                  Audit.C8.Cost E s ∧
                    s ^ h ≤ (2 * h * (2 * K) ^ h) ^ h * m ^ (h + 1) ∧
                      ∀ (v : Fin m → Audit.Spec.Test.Column) (ids : Audit.Row)
                        (inputs Ω : List Audit.Bits),
                        Audit.C8.Ready ids inputs (Audit.C8.finGrid m) v →
                          Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
                            Audit.Spec.Test.Data Ω ids (Audit.C8.columns B E v) ↑d ∧
                              Audit.Spec.Spectrum Ω ids
                                  (Audit.Spec.Test.noise ids (Audit.C8.columns B E v))
                                  (48 * ↑d) ∧
                                ∀ (u : Audit.Packing.Signal),
                                  have ns :=
                                    Audit.Spec.Test.noise ids (Audit.C8.columns B E v);
                                  3 * Audit.Spec.mass ns *
                                      (Audit.Spec.mass Ω ^ 2 -
                                        Audit.Spec.energy ids (Audit.Spec.coef Ω u)) ≤
                                    4 * ↑(810 ^ h) *
                                      (Audit.Spec.mass ns * Audit.Spec.mass Ω ^ 2 +
                                        2 * Audit.Spec.mass Ω * Audit.Spec.corr Ω ns u)
```

## RRZeros

[Module](../MCSPAudit/RRZeros.lean) · 2 named theorems

### 0786 · [Audit.C8.RR.release](../MCSPAudit/RRZeros.lean#L9)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {n m : Nat},
  n ≤ m →
    ∀ (l : List β),
      l.Nodup →
        Audit.C8.RR.Separates A l n →
          ∀ (s : List R),
            s.Nodup →
              (∀ (x : R), x ∈ s → Audit.C8.RR.InL A m x) →
                (∀ (x : R), x ∈ s → ∀ (i : β), i ∈ l → A.ev x i = Audit.C8.nilV) →
                  ∃ r,
                    r.Nodup ∧
                      (∀ (x : R), x ∈ r → Audit.C8.RR.InL A m x) ∧
                        r.length = s.length * 512 ^ l.length
```

### 0787 · [Audit.C8.RR.zeros](../MCSPAudit/RRZeros.lean#L41)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {f : R} {a : Nat},
  f ≠ A.con Audit.C8.nilV →
    Audit.C8.RR.InL A a f →
      ∀ {l : List β}, l.Nodup → (∀ (i : β), i ∈ l → A.ev f i = Audit.C8.nilV) → l.length ≤ a
```
