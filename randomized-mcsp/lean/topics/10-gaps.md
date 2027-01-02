# 10 · Weierstrass gaps and projections

[Catalogue](README.md) · [Guide](../README.md) · [Start in WSMain](../MCSPAudit/WSMain.lean)

14 modules · 52 theorems · Draft 8-9

Transfer section counts into encoder and sample bounds under geometric hypotheses.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[WSCount](#wscount) · [WSEnd](#wsend) · [WSGrowth](#wsgrowth) · [WSGS](#wsgs) · [WSInterpolation](#wsinterpolation) · [WSKummer](#wskummer) · [WSLevel](#wslevel) · [WSMain](#wsmain) · [WSProjection](#wsprojection) · [WSRamification](#wsramification) · [WSRows](#wsrows) · [WSSample](#wssample) · [WSShared](#wsshared) · [WSSplit](#wssplit)

## WSCount

[Module](../MCSPAudit/WSCount.lean) · 5 named theorems

### 0788 · [Audit.C8.WS.hit_size](../MCSPAudit/WSCount.lean#L10)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) (a : Nat),
  (Audit.C8.WS.hits A a).length = a + 1 - Audit.C8.RR.gaps A a
```

### 0789 · [Audit.C8.WS.below](../MCSPAudit/WSCount.lean#L22)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {s : List Nat} {a : Nat},
  s.Nodup →
    (∀ (x : Nat), x ∈ s → x ≤ a ∧ Audit.C8.RR.occurs A x) →
      s.length ≤ a + 1 - Audit.C8.RR.gaps A a
```

### 0790 · [Audit.C8.WS.occurs_add](../MCSPAudit/WSCount.lean#L31)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {n m : Nat},
  Audit.C8.RR.occurs A n → Audit.C8.RR.occurs A m → Audit.C8.RR.occurs A (n + m)
```

### 0791 · [Audit.C8.WS.multiple](../MCSPAudit/WSCount.lean#L44)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {n : Nat},
  Audit.C8.RR.occurs A n → ∀ (k : Nat), Audit.C8.RR.occurs A (n * k)
```

### 0792 · [Audit.C8.WS.sufficient](../MCSPAudit/WSCount.lean#L50)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {s : List Nat} {a n : Nat},
  s.Nodup →
    (∀ (x : Nat), x ∈ s → x ≤ a ∧ Audit.C8.RR.occurs A x) →
      n ≤ 9 * s.length → n ≤ 9 * (a + 1 - Audit.C8.RR.gaps A a)
```

## WSEnd

[Module](../MCSPAudit/WSEnd.lean) · 2 named theorems

### 0793 · [Audit.C8.Projection.power_readouts](../MCSPAudit/WSEnd.lean#L12)

```lean
∀ {F : Type} {ids : Audit.Row} {inputs : List Audit.Bits} {js : List Audit.Spec.Test.Column}
  {r : Nat} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F} {ι : Type}
  (coords : F → Audit.C8.Vec ι) (l : List ι),
  (∀ (c : F), ∃ u, ∀ (x : F), K.read c x = Audit.C8.dot l u (coords x)) →
    (∀ (t : Nat),
        t < r →
          ∀ (j : ι),
            Audit.Spec.Test.Built ids js inputs fun i =>
              Audit.Spec.Test.one ids i && coords (Audit.C8.Projection.pow K (X i) t) j) →
      ∀ (t : Nat),
        t < r →
          ∀ (c : F),
            Audit.Spec.Test.Built ids js inputs
              (Audit.C8.Projection.signal K ids c fun i => Audit.C8.Projection.pow K (X i) t)
```

### 0794 · [Audit.C8.Projection.repair_from_powers](../MCSPAudit/WSEnd.lean#L38)

```lean
∀ {β F : Type} {ids : Audit.Row} {inputs : List Audit.Bits} {B : Audit.C8.Grid β}
  {Ω : List Audit.Bits} {r : Nat} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F}
  {m h J M d : Nat} {enc : Audit.C8.Code (Fin m) β} {pairs : Fin m → Audit.Spec.Test.Column}
  {base : Audit.Bits} {A : List Audit.Bits} {o : Audit.Program.Wire}
  {p : List Audit.Program.Op} {P : Audit.Row} {R b : Nat},
  Audit.C8.Fast m h J M B enc d →
    Audit.C8.Ready ids inputs (Audit.C8.finGrid m) pairs →
      (∀ (x : Audit.Bits), x ∈ inputs → ∃ i, Audit.Spec.Test.ma ids (pairs i) = x) →
        (∀ (t : Nat),
            t < r →
              ∀ (c : F),
                Audit.Spec.Test.Built ids (List.map pairs (Audit.C8.finGrid m).pts) inputs
                  (Audit.C8.Projection.signal K ids c fun i =>
                    Audit.C8.Projection.pow K (X i) t)) →
          (∀ (i : Nat), i ∈ ids → ∀ (j : Nat), j ∈ ids → X i = X j → i = j) →
            Audit.C8.Projection.Coset Ω ids (Audit.C8.columns B enc pairs) base →
              List.Nodup ids →
                (∀ (z : Audit.Packing.Signal),
                    ∃ i, i ∈ ids ∧ ∀ (x : Audit.Bits), x ∈ inputs → z x = x i) →
                  (∃ rest,
                      Audit.Spec.Table Ω (Audit.Spec.basis ids rest) ∧
                        ∀ (f : Audit.Packing.Signal), f ∈ rest → Audit.Spec.Test.Linear f) →
                    Audit.Packing.Sample Ω A o p ids P R b →
                      ids ≠ [] →
                        6 ≤ r →
                          have τ :=
                            Audit.Packing.slack p.length (List.length ids)
                              (Audit.Packing.lossK p.length (List.length ids) (List.length P)
                                R b);
                          ∃ w,
                            (∀ (j : Nat), (w j).src ∈ ids) ∧
                              ↑(Audit.total Ω (Audit.Repair.U o p w)) ≤
                                26 * ↑(M ^ h) * Audit.Spec.mass Ω * ↑τ
```

## WSGrowth

[Module](../MCSPAudit/WSGrowth.lean) · 6 named theorems

### 0795 · [Audit.C8.WS.scale_estimate](../MCSPAudit/WSGrowth.lean#L10)

```lean
∀ (D n g : Nat),
  1 ≤ n →
    30 * n + 300 ≤ D →
      465 * g ≤ 11753 * D + 465 →
        17 * Audit.C8.WS.degreeAt D < Audit.C8.WS.lengthAt D ∧
          n ≤ 9 * (Audit.C8.WS.degreeAt D + 1 - g) ∧
            n ≤ 45 * Audit.C8.WS.lengthAt D ∧
              45 * Audit.C8.WS.lengthAt D ≤
                283 * (Audit.C8.WS.lengthAt D - 17 * Audit.C8.WS.degreeAt D)
```

### 0796 · [Audit.C8.WS.direct](../MCSPAudit/WSGrowth.lean#L17)

```lean
∀ {β R : Type} {A : Audit.C8.RR.Pointed β R} {D n : Nat} {w : List Nat},
  1 ≤ n →
    30 * n + 300 ≤ D →
      ∀ (s : Audit.C8.WS.Split A (Audit.C8.WS.degreeAt D) w),
        w.length = D →
          465 * w.sum ≤ 12218 * D →
            n ≤ 9 * (Audit.C8.WS.degreeAt D + 1 - Audit.C8.RR.gaps A (Audit.C8.WS.degreeAt D))
```

### 0797 · [Audit.C8.WS.select_degree](../MCSPAudit/WSGrowth.lean#L32)

```lean
∀ {F : Audit.C8.RR.Family} {D : Nat → Nat},
  Audit.C8.WS.Levels F D → ∀ {n : Nat}, 1 ≤ n → ∃ i, 30 * n + 300 ≤ D i ∧ D i ≤ 84480 * n
```

### 0798 · [Audit.C8.WS.growth_supply](../MCSPAudit/WSGrowth.lean#L43)

```lean
∀ {F : Audit.C8.RR.Family} {D : Nat → Nat},
  Audit.C8.WS.Levels F D →
    (∀ (i : Nat),
        330 ≤ D i →
          465 * Audit.C8.RR.gaps (F.data i) (Audit.C8.WS.degreeAt (D i)) ≤
            11753 * D i + 465) →
      Audit.C8.RR.Supply F (45 * 511 * 84480) 283
```

### 0799 · [Audit.C8.WS.split_supply](../MCSPAudit/WSGrowth.lean#L54)

```lean
∀ {F : Audit.C8.RR.Family} {D : Nat → Nat},
  Audit.C8.WS.Levels F D →
    (∀ (i : Nat),
        330 ≤ D i →
          ∃ w,
            w.length = D i ∧
              465 * w.sum ≤ 12218 * D i ∧
                Nonempty (Audit.C8.WS.Split (F.data i) (Audit.C8.WS.degreeAt (D i)) w)) →
      Audit.C8.RR.Supply F (45 * 511 * 84480) 283
```

### 0800 · [Audit.C8.WS.genus_supply](../MCSPAudit/WSGrowth.lean#L64)

```lean
∀ {F : Audit.C8.RR.Family} {D : Nat → Nat},
  Audit.C8.WS.Levels F D →
    ∀ (g : Nat → Nat),
      (∀ (i : Nat), Audit.C8.RR.Late (F.data i) (g i)) →
        (∀ (i : Nat), 330 ≤ D i → 465 * g i ≤ 11753 * D i + 465) →
          Audit.C8.RR.Supply F (45 * 511 * 84480) 283
```

## WSGS

[Module](../MCSPAudit/WSGS.lean) · 3 named theorems

### 0801 · [Audit.C8.WS.tail_count](../MCSPAudit/WSGS.lean#L14)

```lean
∀ {β R : Type} (q m a : Nat) (A : Audit.C8.RR.Pointed β R),
  (∀ (x : Nat), Audit.C8.WS.gs q m x → Audit.C8.RR.occurs A x) →
    a + 1 - Audit.C8.WS.conductor q m ≤ a + 1 - Audit.C8.RR.gaps A a
```

### 0802 · [Audit.C8.WS.square_field_test](../MCSPAudit/WSGS.lean#L31)

```lean
¬∃ q, q * q = 512
```

### 0803 · [Audit.C8.WS.small_gs](../MCSPAudit/WSGS.lean#L38)

```lean
∀ (m x : Nat),
  Audit.C8.WS.gs 16 (m + 1) x → 283 * x ≤ 210 * 16 ^ (m + 1) → ∃ k, k ≤ 11 ∧ x = 16 ^ m * k
```

## WSInterpolation

[Module](../MCSPAudit/WSInterpolation.lean) · 3 named theorems

### 0804 · [Audit.C8.Projection.isolate](../MCSPAudit/WSInterpolation.lean#L9)

```lean
∀ {F : Type} {ids : Audit.Row} {js : List Audit.Spec.Test.Column} {r : Nat}
  {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F},
  Audit.C8.Projection.Powers K X ids js r →
    (∀ (i : Nat), i ∈ ids → ∀ (j : Nat), j ∈ ids → X i = X j → i = j) →
      ∀ (i : Nat),
        i ∈ ids →
          ∀ (l : Audit.Row),
            l ⊆ ids →
              ¬i ∈ l →
                List.length l < r →
                  ∃ f,
                    Audit.C8.Projection.Shows K X ids js (r - List.length l) f ∧
                      f i ≠ K.z ∧ ∀ (j : Nat), j ∈ l → f j = K.z
```

### 0805 · [Audit.C8.Projection.delta](../MCSPAudit/WSInterpolation.lean#L37)

```lean
∀ {F : Type} {ids : Audit.Row} {js : List Audit.Spec.Test.Column} {r : Nat}
  {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F},
  Audit.C8.Projection.Powers K X ids js r →
    (∀ (i : Nat), i ∈ ids → ∀ (j : Nat), j ∈ ids → X i = X j → i = j) →
      ∀ (i : Nat),
        i ∈ ids →
          ∀ (l : Audit.Row),
            l ⊆ ids →
              ¬i ∈ l →
                List.length l < r →
                  ∃ v, Audit.C8.Span ids js v ∧ v i = true ∧ ∀ (j : Nat), j ∈ l → v j = false
```

### 0806 · [Audit.C8.Projection.interpolate](../MCSPAudit/WSInterpolation.lean#L49)

```lean
∀ {F : Type} {ids : Audit.Row} {js : List Audit.Spec.Test.Column} {Ω : List Audit.Bits}
  {r : Nat} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F},
  Audit.C8.Projection.Powers K X ids js r →
    (∀ (i : Nat), i ∈ ids → ∀ (j : Nat), j ∈ ids → X i = X j → i = j) →
      0 < Ω.length →
        (∀ (x : Audit.Bits),
            x ∈ Ω → ∀ (v : Audit.Bits), Audit.C8.Span ids js v → Audit.Program.add x v ∈ Ω) →
          Audit.Spec.projects Ω ids r
```

## WSKummer

[Module](../MCSPAudit/WSKummer.lean) · 4 named theorems

### 0807 · [Audit.C8.WS.clears](../MCSPAudit/WSKummer.lean#L11)

```lean
∀ (r : Nat), 32 * r ≤ 511 * Audit.C8.WS.clearB r ∧ 240 * r ≤ 4088 * Audit.C8.WS.clearB r
```

### 0808 · [Audit.C8.WS.edge](../MCSPAudit/WSKummer.lean#L14)

```lean
Audit.C8.WS.clearB 16 = 2 ∧ Audit.C8.WS.weight 16 = 4336 ∧ 511 * 1 < 32 * 16
```

### 0809 · [Audit.C8.WS.infinity](../MCSPAudit/WSKummer.lean#L36)

```lean
∀ {β R : Type} {A : Audit.C8.RR.Pointed β R} {V : Type} (C : Audit.C8.WS.Chart A V),
  C.u C.Q = -511 ∧ C.x C.Q = 240 ∧ C.den C.Q = -4088
```

### 0810 · [Audit.C8.WS.orders](../MCSPAudit/WSKummer.lean#L45)

```lean
∀ {β R : Type} {A : Audit.C8.RR.Pointed β R} {V : Type} (C : Audit.C8.WS.Chart A V)
  (r k : Nat), Audit.C8.RR.occurs A (Audit.C8.WS.weight r + 511 * k)
```

## WSLevel

[Module](../MCSPAudit/WSLevel.lean) · 7 named theorems

### 0811 · [Audit.C8.WS.distinct](../MCSPAudit/WSLevel.lean#L6)

```lean
∀ (r s k j : Nat),
  r < s → s < 511 → Audit.C8.WS.weight r + 511 * k ≠ Audit.C8.WS.weight s + 511 * j
```

### 0812 · [Audit.C8.WS.witness_nd](../MCSPAudit/WSLevel.lean#L18)

```lean
∀ (a : Nat), (Audit.C8.WS.witnesses a).Nodup
```

### 0813 · [Audit.C8.WS.count_bound](../MCSPAudit/WSLevel.lean#L21)

```lean
∀ {β R : Type} {A : Audit.C8.RR.Pointed β R} {V : Type} (C : Audit.C8.WS.Chart A V) (a : Nat),
  Audit.C8.WS.total Audit.C8.WS.weight a 511 511 ≤ a + 1 - Audit.C8.RR.gaps A a
```

### 0814 · [Audit.C8.WS.first_count](../MCSPAudit/WSLevel.lean#L31)

```lean
Audit.C8.WS.total Audit.C8.WS.weight 6471 511 511 = 1405
```

### 0815 · [Audit.C8.WS.first_parameters](../MCSPAudit/WSLevel.lean#L33)

```lean
511 * 256 = 130816 ∧
  14 * 130816 / 283 = 6471 ∧ 130816 - 17 * 6471 = 20809 ∧ 45 * 130816 ≤ 283 * 20809
```

### 0816 · [Audit.C8.WS.first_bound](../MCSPAudit/WSLevel.lean#L37)

```lean
∀ {β R : Type} {A : Audit.C8.RR.Pointed β R} {V : Type} (C : Audit.C8.WS.Chart A V),
  12645 ≤ 9 * (6471 + 1 - Audit.C8.RR.gaps A 6471)
```

### 0817 · [Audit.C8.WS.first_code](../MCSPAudit/WSLevel.lean#L43)

```lean
∀ {β R : Type} {A : Audit.C8.RR.Pointed β R} {V : Type} (C : Audit.C8.WS.Chart A V)
  (B : Audit.C8.Grid β),
  B.pts.length = 130816 →
    ∃ δ T E, T.pts.length = 5886720 ∧ Audit.C8.Apart T.pts (Audit.C8.image E) 20809
```

## WSMain

[Module](../MCSPAudit/WSMain.lean) · 3 named theorems

### 0818 · [Audit.C8.WS.from_many](../MCSPAudit/WSMain.lean#L6)

```lean
∀ {β R : Type} (A : Audit.C8.RR.Pointed β R) {g : Nat},
  Audit.OnePoint.Many (Audit.C8.RR.InL A) g → ∀ (a : Nat), Audit.C8.RR.gaps A a ≤ g
```

### 0819 · [Audit.C8.WS.from_library_data](../MCSPAudit/WSMain.lean#L10)

```lean
∀ {F : Audit.C8.RR.Family} {D : Nat → Nat},
  Audit.C8.WS.Levels F D →
    ∀ (g : Nat → Nat),
      (∀ (i : Nat), Audit.OnePoint.Many (Audit.C8.RR.InL (F.data i)) (g i)) →
        (∀ (i : Nat), 330 ≤ D i → 465 * g i ≤ 11753 * D i + 465) →
          Audit.C8.RR.Supply F (45 * 511 * 84480) 283
```

### 0820 · [Audit.C8.Projection.level_to_repair](../MCSPAudit/WSMain.lean#L21)

```lean
∀ {T : Audit.C8.RR.Family} {D : Nat → Nat},
  Audit.C8.WS.Levels T D →
    ∀ (g : Nat → Nat),
      (∀ (i : Nat), Audit.OnePoint.Many (Audit.C8.RR.InL (T.data i)) (g i)) →
        (∀ (i : Nat), 330 ≤ D i → 465 * g i ≤ 11753 * D i + 465) →
          ∀ {m h : Nat},
            1 ≤ m →
              1 ≤ h →
                ∃ β B enc d s,
                  Audit.C8.Fast m h (45 * 511 * 84480) 283 B enc d ∧
                    Audit.C8.Cost enc s ∧
                      s ^ h ≤ (2 * h * (2 * (45 * 511 * 84480)) ^ h) ^ h * m ^ (h + 1) ∧
                        ∀ {F : Type} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F}
                          {ids : Audit.Row} {pairs : Fin m → Audit.Spec.Test.Column}
                          {inputs Ω : List Audit.Bits} {r : Nat} {base : Audit.Bits}
                          {A : List Audit.Bits} {o : Audit.Program.Wire}
                          {p : List Audit.Program.Op} {P : Audit.Row} {R b : Nat},
                          Audit.C8.Ready ids inputs (Audit.C8.finGrid m) pairs →
                            (∀ (x : Audit.Bits),
                                x ∈ inputs → ∃ i, Audit.Spec.Test.ma ids (pairs i) = x) →
                              (∀ (t : Nat),
                                  t < r →
                                    ∀ (c : F),
                                      Audit.Spec.Test.Built ids
                                        (List.map pairs (Audit.C8.finGrid m).pts) inputs
                                        (Audit.C8.Projection.signal K ids c fun i =>
                                          Audit.C8.Projection.pow K (X i) t)) →
                                (∀ (i : Nat),
                                    i ∈ ids → ∀ (j : Nat), j ∈ ids → X i = X j → i = j) →
                                  Audit.C8.Projection.Coset Ω ids
                                      (Audit.C8.columns B enc pairs) base →
                                    List.Nodup ids →
                                      (∀ (z : Audit.Packing.Signal),
                                          ∃ i,
                                            i ∈ ids ∧
                                              ∀ (x : Audit.Bits), x ∈ inputs → z x = x i) →
                                        (∃ rest,
                                            Audit.Spec.Table Ω (Audit.Spec.basis ids rest) ∧
                                              ∀ (f : Audit.Packing.Signal),
                                                f ∈ rest → Audit.Spec.Test.Linear f) →
                                          Audit.Packing.Sample Ω A o p ids P R b →
                                            ids ≠ [] →
                                              6 ≤ r →
                                                have τ :=
                                                  Audit.Packing.slack p.length
                                                    (List.length ids)
                                                    (Audit.Packing.lossK p.length
                                                      (List.length ids) (List.length P) R b);
                                                ∃ w,
                                                  (∀ (j : Nat), (w j).src ∈ ids) ∧
                                                    ↑(Audit.total Ω (Audit.Repair.U o p w)) ≤
                                                      26 * ↑(283 ^ h) * Audit.Spec.mass Ω * ↑τ
```

## WSProjection

[Module](../MCSPAudit/WSProjection.lean) · 3 named theorems

### 0821 · [Audit.C8.Projection.lift_built](../MCSPAudit/WSProjection.lean#L7)

```lean
∀ {α β : Type} {ids : Audit.Row} {v : α → Audit.Spec.Test.Column} {inputs : List Audit.Bits}
  {E : Audit.C8.Code α β} {B : Audit.C8.Grid β} (A : Audit.C8.Grid α),
  (∀ (x : Audit.Bits), x ∈ inputs → Audit.C8.Span ids (Audit.C8.columns B E v) x) →
    ∀ {x : Audit.Bits},
      Audit.Spec.Test.Built ids (List.map v A.pts) inputs x →
        Audit.C8.Span ids (Audit.C8.columns B E v) x
```

### 0822 · [Audit.C8.Projection.lift_raw](../MCSPAudit/WSProjection.lean#L18)

```lean
∀ {α β : Type} {ids : Audit.Row} {v : α → Audit.Spec.Test.Column} {inputs : List Audit.Bits}
  (B : Audit.C8.Grid β) (E : Audit.C8.Code α β),
  (∀ (x : Audit.Bits), x ∈ inputs → ∃ i, Audit.Spec.Test.ma ids (v i) = x) →
    ∀ (x : Audit.Bits), x ∈ inputs → Audit.C8.Span ids (Audit.C8.columns B E v) x
```

### 0823 · [Audit.C8.Projection.linear_factor](../MCSPAudit/WSProjection.lean#L63)

```lean
∀ {F : Type} {ids : Audit.Row} {js : List Audit.Spec.Test.Column}
  (K : Audit.C8.Projection.Arithmetic F) (X : Nat → F) {r : Nat} {f : Nat → F},
  Audit.C8.Projection.Shows K X ids js (r + 1) f →
    ∀ (y : F), Audit.C8.Projection.Shows K X ids js r fun i => K.mul (K.plus (X i) y) (f i)
```

## WSRamification

[Module](../MCSPAudit/WSRamification.lean) · 4 named theorems

### 0824 · [Audit.C8.WS.aggregate](../MCSPAudit/WSRamification.lean#L11)

```lean
∀ {p q : Nat} (v : Audit.C8.WS.Fibre),
  (∀ (z : Nat × Nat), z ∈ v → p * z.snd ≤ q * z.fst) →
    p * Audit.C8.WS.diffSum v ≤ q * Audit.C8.WS.degreeSum v
```

### 0825 · [Audit.C8.WS.genus_from_local](../MCSPAudit/WSRamification.lean#L31)

```lean
∀ {D g : Nat} (t : Audit.C8.WS.LocalData D g), 465 * g ≤ 11753 * D + 465
```

### 0826 · [Audit.C8.WS.levels_from_steps](../MCSPAudit/WSRamification.lean#L40)

```lean
∀ {F : Audit.C8.RR.Family} {D : Nat → Nat},
  D 0 = 1 →
    (∀ (i : Nat), D i < D (i + 1) ∧ D (i + 1) ≤ 256 * D i) →
      (∀ (i : Nat), (F.points i).pts.length = Audit.C8.WS.lengthAt (D i)) →
        Audit.C8.WS.Levels F D
```

### 0827 · [Audit.C8.WS.from_ramification](../MCSPAudit/WSRamification.lean#L51)

```lean
∀ {F : Audit.C8.RR.Family} {D : Nat → Nat},
  Audit.C8.WS.Levels F D →
    ∀ (g : Nat → Nat),
      (∀ (i : Nat), Audit.OnePoint.Many (Audit.C8.RR.InL (F.data i)) (g i)) →
        ∀ (data : (i : Nat) → 330 ≤ D i → Audit.C8.WS.LocalData (D i) (g i)),
          Audit.C8.RR.Supply F (45 * 511 * 84480) 283
```

## WSRows

[Module](../MCSPAudit/WSRows.lean) · 3 named theorems

### 0828 · [Audit.C8.WS.rows_length](../MCSPAudit/WSRows.lean#L18)

```lean
∀ (w : Nat → Nat) (a d n : Nat), (Audit.C8.WS.rows w a d n).length = Audit.C8.WS.total w a d n
```

### 0829 · [Audit.C8.WS.rows_mem](../MCSPAudit/WSRows.lean#L23)

```lean
∀ {w : Nat → Nat} {a d n x : Nat},
  0 < d → (x ∈ Audit.C8.WS.rows w a d n ↔ x ≤ a ∧ ∃ r, r < n ∧ ∃ k, x = w r + d * k)
```

### 0830 · [Audit.C8.WS.rows_nd](../MCSPAudit/WSRows.lean#L48)

```lean
∀ {w : Nat → Nat} {a d n : Nat},
  0 < d →
    (∀ (r s k j : Nat), r < s → s < n → w r + d * k ≠ w s + d * j) →
      (Audit.C8.WS.rows w a d n).Nodup
```

## WSSample

[Module](../MCSPAudit/WSSample.lean) · 6 named theorems

### 0831 · [Audit.C8.Projection.coset_pos](../MCSPAudit/WSSample.lean#L12)

```lean
∀ {ids : Audit.Row} {js : List Audit.Spec.Test.Column} {Ω : List Audit.Bits} {o : Audit.Bits},
  Audit.C8.Projection.Coset Ω ids js o → 0 < Ω.length
```

### 0832 · [Audit.C8.Projection.coset_span](../MCSPAudit/WSSample.lean#L17)

```lean
∀ {ids : Audit.Row} {js : List Audit.Spec.Test.Column} {Ω : List Audit.Bits} {o : Audit.Bits},
  Audit.C8.Projection.Coset Ω ids js o →
    ∀ (x : Audit.Bits),
      x ∈ Ω → ∀ (y : Audit.Bits), y ∈ Ω → Audit.C8.Span ids js (Audit.Program.add x y)
```

### 0833 · [Audit.C8.Projection.coset_closed](../MCSPAudit/WSSample.lean#L25)

```lean
∀ {ids : Audit.Row} {js : List Audit.Spec.Test.Column} {Ω : List Audit.Bits} {o : Audit.Bits},
  Audit.C8.Projection.Coset Ω ids js o →
    ∀ (x : Audit.Bits),
      x ∈ Ω → ∀ (v : Audit.Bits), Audit.C8.Span ids js v → Audit.Program.add x v ∈ Ω
```

### 0834 · [Audit.C8.Projection.count_once](../MCSPAudit/WSSample.lean#L32)

```lean
∀ {l : List Audit.Bits}, l.Nodup → ∀ (x : Audit.Bits), List.count x l = if x ∈ l then 1 else 0
```

### 0835 · [Audit.C8.Projection.coset_uniform](../MCSPAudit/WSSample.lean#L42)

```lean
∀ {ids : Audit.Row} {js : List Audit.Spec.Test.Column} {Ω : List Audit.Bits} {o : Audit.Bits},
  Audit.C8.Projection.Coset Ω ids js o → Ω.Nodup → Audit.Guards.Uniform Ω
```

### 0836 · [Audit.C8.Projection.from_powers](../MCSPAudit/WSSample.lean#L58)

```lean
∀ {α β F : Type} {ids : Audit.Row} {v : α → Audit.Spec.Test.Column} {inputs : List Audit.Bits}
  {E : Audit.C8.Code α β} {B : Audit.C8.Grid β} {Ω : List Audit.Bits} {r : Nat}
  {o : Audit.Bits} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F} (A : Audit.C8.Grid α),
  (∀ (x : Audit.Bits), x ∈ inputs → ∃ i, Audit.Spec.Test.ma ids (v i) = x) →
    (∀ (t : Nat),
        t < r →
          ∀ (c : F),
            Audit.Spec.Test.Built ids (List.map v A.pts) inputs
              (Audit.C8.Projection.signal K ids c fun i =>
                Audit.C8.Projection.pow K (X i) t)) →
      (∀ (i : Nat), i ∈ ids → ∀ (j : Nat), j ∈ ids → X i = X j → i = j) →
        Audit.C8.Projection.Coset Ω ids (Audit.C8.columns B E v) o →
          Ω.Nodup → Audit.Guards.Uniform Ω ∧ Audit.Spec.projects Ω ids r
```

## WSShared

[Module](../MCSPAudit/WSShared.lean) · 0 named theorems

This module supplies definitions used in other modules.

## WSSplit

[Module](../MCSPAudit/WSSplit.lean) · 3 named theorems

### 0837 · [Audit.C8.WS.cap_le](../MCSPAudit/WSSplit.lean#L10)

```lean
∀ (a : Nat) (w : List Nat), w.length * (a + 1) ≤ Audit.C8.WS.capacity a w + w.sum
```

### 0838 · [Audit.C8.WS.split_dimension](../MCSPAudit/WSSplit.lean#L30)

```lean
∀ {β R : Type} {A : Audit.C8.RR.Pointed β R} {a : Nat} {w : List Nat}
  (s : Audit.C8.WS.Split A a w),
  Audit.C8.WS.capacity a w ≤ (w.length - 1) * a + (a + 1 - Audit.C8.RR.gaps A a)
```

### 0839 · [Audit.C8.WS.split_gaps](../MCSPAudit/WSSplit.lean#L62)

```lean
∀ {β R : Type} {A : Audit.C8.RR.Pointed β R} {a : Nat} {w : List Nat}
  (s : Audit.C8.WS.Split A a w), 0 < w.length → Audit.C8.RR.gaps A a + w.length ≤ w.sum + 1
```
