# 11 · Sampling with two-sided error

[Catalogue](README.md) · [Guide](../README.md) · [Start in SAMain](../MCSPAudit/SAMain.lean)

26 modules · 87 theorems · Draft 2, 9-10

Choose tests before the seed and retain the entire uniform list on every successful draw.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[SAAddresses](#saaddresses) · [SABoundary](#saboundary) · [SAChecks](#sachecks) · [SACompile](#sacompile) · [SAConstruct](#saconstruct) · [SACount](#sacount) · [SADistribution](#sadistribution) · [SADual](#sadual) · [SAEnd](#saend) · [SAFinite](#safinite) · [SAFix](#safix) · [SAFlip](#saflip) · [SAFrequency](#safrequency) · [SAHistory](#sahistory) · [SAInner](#sainner) · [SAMain](#samain) · [SAMasks](#samasks) · [SAPatch](#sapatch) · [SAPeriod](#saperiod) · [SAPlan](#saplan) · [SASerialize](#saserialize) · [SASpace](#saspace) · [SASupport](#sasupport) · [SASymmetry](#sasymmetry) · [SATable](#satable) · [SATranslate](#satranslate)

## SAAddresses

[Module](../MCSPAudit/SAAddresses.lean) · 3 named theorems

### 0840 · [Audit.Sampling.bits_exist](../MCSPAudit/SAAddresses.lean#L11)

```lean
∀ (n : Nat) (f : Nat → Bool), ∃ i, i < 2 ^ n ∧ ∀ (j : Nat), j < n → i.testBit j = f j
```

### 0841 · [Audit.Sampling.canonical](../MCSPAudit/SAAddresses.lean#L26)

```lean
∀ (n : Nat), Audit.Sampling.Addresses (Audit.Sampling.rows n) (Audit.Sampling.rawInputs n)
```

### 0842 · [Audit.Sampling.lengths](../MCSPAudit/SAAddresses.lean#L46)

```lean
∀ (n : Nat), (Audit.Sampling.rows n).length = 2 ^ n ∧ (Audit.Sampling.rawInputs n).length = n
```

## SABoundary

[Module](../MCSPAudit/SABoundary.lean) · 2 named theorems

### 0843 · [Audit.Sampling.even_size](../MCSPAudit/SABoundary.lean#L8)

```lean
∀ {Ω : List Audit.Bits},
  Ω.Nodup → Audit.Guards.Uniform Ω → 2 ≤ Ω.length → ∃ k, 2 * k = Ω.length
```

### 0844 · [Audit.Sampling.boundary](../MCSPAudit/SABoundary.lean#L36)

```lean
∀ {Ω : List Audit.Bits} {truth : Audit.Packing.Signal},
  Ω.Nodup →
    Audit.Guards.Uniform Ω →
      4 ≤ Ω.length →
        (∀ (x : Audit.Bits), x ∈ Ω → truth x = true) →
          (∀ (x : Audit.Bits),
              List.countP (fun z => Audit.Sampling.omitOne truth z x != truth x) Ω ≤ 1) ∧
            ∀ (z : Audit.Bits),
              z ∈ Ω →
                Audit.Sampling.omitOne truth z z = false ∧
                  (List.filter (Audit.Sampling.omitOne truth z) Ω).length + 1 = Ω.length ∧
                    ¬Audit.Guards.Uniform (List.filter (Audit.Sampling.omitOne truth z) Ω)
```

## SAChecks

[Module](../MCSPAudit/SAChecks.lean) · 1 named theorems

### 0845 · [Audit.Sampling.test_list](../MCSPAudit/SAChecks.lean#L13)

```lean
∀ {ids P : Audit.Row} {A : List Audit.Bits} {truth : Audit.Packing.Signal} {r : Nat},
  List.Nodup ids →
    ids ≠ [] →
      Audit.Sampling.Patch ids P A truth →
        (∀ (v : Audit.Bits),
            Audit.X7.Short ids r v → ∃ x, truth (Audit.Program.add x v) ≠ truth x) →
          ∀ (R : Nat),
            ∃ tests,
              Audit.X7.Checks A tests truth ids P R r ∧
                tests.length ≤ Audit.Sampling.budget (List.length ids) A.length R r
```

## SACompile

[Module](../MCSPAudit/SACompile.lean) · 5 named theorems

### 0846 · [Audit.Sampling.read_lift](../MCSPAudit/SACompile.lean#L11)

```lean
∀ (x : Audit.Bits), Audit.Sampling.read (Audit.Sampling.liftBits x) = x
```

### 0847 · [Audit.Sampling.simulate](../MCSPAudit/SACompile.lean#L15)

```lean
∀ {U : Audit.Sampling.Bank} {s : Nat} {P : Audit.C8.Pool} {fs : Audit.X7.Forms},
  Audit.X7.Can (fun x => True) P s fs →
    (∀ (a : Audit.Packing.Signal), P a → U (Audit.Sampling.read a)) →
      ∃ V,
        Audit.Sampling.Build U V s ∧
          ∀ (a : Audit.Packing.Signal), a ∈ fs → V (Audit.Sampling.read a)
```

### 0848 · [Audit.Sampling.encode](../MCSPAudit/SACompile.lean#L30)

```lean
∀ {U : Audit.Sampling.Bank} {α β : Type} {s : Nat} {E : Audit.C8.Code α β},
  Audit.C8.Cost E s →
    ∀ (B : Audit.C8.Grid β) (xs : α → Audit.Bits),
      U Audit.Packing.zero →
        (∀ (i : α), U (xs i)) →
          ∃ V, Audit.Sampling.Build U V s ∧ ∀ (j : β), V fun i => E.enc (fun t => xs t i) j
```

### 0849 · [Audit.Sampling.available.mono](../MCSPAudit/SACompile.lean#L54)

```lean
∀ {ids : Audit.Row} {U V : Audit.Sampling.Bank} {n : Nat} {x : Audit.Bits},
  Audit.Sampling.available U ids x →
    Audit.Sampling.Build U V n → Audit.Sampling.available V ids x
```

### 0850 · [Audit.Sampling.products](../MCSPAudit/SACompile.lean#L59)

```lean
∀ {U : Audit.Sampling.Bank} (js : List Audit.Spec.Test.Column),
  (∀ (j : Audit.Spec.Test.Column), j ∈ js → U j.a ∧ U j.b) →
    ∀ (ids : Audit.Row),
      ∃ V,
        Audit.Sampling.Build U V js.length ∧
          ∀ (j : Audit.Spec.Test.Column),
            j ∈ js → Audit.Sampling.available V ids (Audit.Spec.Test.mc ids j)
```

## SAConstruct

[Module](../MCSPAudit/SAConstruct.lean) · 2 named theorems

### 0851 · [Audit.Sampling.positive](../MCSPAudit/SAConstruct.lean#L12)

```lean
∀ {ids : Audit.Row} {α β : Type} {inputs : List Audit.Bits} {s k n : Nat}
  {E : Audit.C8.Code α β} {B : Audit.C8.Grid β} {v : α → Audit.Spec.Test.Column},
  (∃ V,
      Audit.Sampling.Build (Audit.Sampling.initial inputs) V k ∧
        ∀ (i : α), V (v i).a ∧ V (v i).b) →
    Audit.C8.Cost E n →
      Audit.Sampling.innerCost k n B.pts.length ≤ s →
        ∀ {x : Audit.Bits},
          Audit.C8.Span ids (Audit.C8.columns B E v) x →
            Audit.Sampling.mcsp ids inputs s x = true
```

### 0852 · [Audit.Sampling.construct](../MCSPAudit/SAConstruct.lean#L48)

```lean
∀ {ids : Audit.Row} {β F : Type} {inputs : List Audit.Bits} {s k n w m h J M d : Nat}
  {B : Audit.C8.Grid β} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F}
  {v : Fin m → Audit.Spec.Test.Column} {E : Audit.C8.Code (Fin m) β},
  Audit.Sampling.Source ids inputs v k w K X →
    Audit.C8.Fast m h J M B E d →
      Audit.C8.Cost E n →
        Audit.Sampling.innerCost k n B.pts.length ≤ s →
          2 ≤ w → ∃ Ω, Audit.Sampling.Draws Ω ids inputs (Audit.C8.columns B E v) s w d
```

## SACount

[Module](../MCSPAudit/SACount.lean) · 4 named theorems

### 0853 · [Audit.Sampling.tokens](../MCSPAudit/SACount.lean#L14)

```lean
∀ (x : Audit.Sampling.Token), x ∈ Audit.Sampling.alphabet
```

### 0854 · [Audit.Sampling.listed](../MCSPAudit/SACount.lean#L33)

```lean
∀ {p : List Audit.Sampling.Token} {l s : Nat},
  p.length ≤ l → List.countP Option.isSome p ≤ s → p ∈ Audit.Sampling.streams l s
```

### 0855 · [Audit.Sampling.streams_le](../MCSPAudit/SACount.lean#L55)

```lean
∀ (l s : Nat), (Audit.Sampling.streams l s).length < 2 ^ (l + 1) * 16 ^ s
```

### 0856 · [Audit.Sampling.count_mcsp](../MCSPAudit/SACount.lean#L80)

```lean
∀ {ids : Audit.Row} {A inputs : List Audit.Bits} {s : Nat},
  A.Nodup →
    (∀ (x : Audit.Bits), x ∈ A → Audit.Sampling.mcsp ids inputs s x = true) →
      A.length ≤ Audit.Sampling.countBound inputs.length s
```

## SADistribution

[Module](../MCSPAudit/SADistribution.lean) · 3 named theorems

### 0857 · [Audit.Sampling.union_all](../MCSPAudit/SADistribution.lean#L16)

```lean
∀ {truth : Audit.Packing.Signal} {At : (Audit.Sampling.Seed → Prop) → Nat → Prop}
  {support : Audit.Sampling.Seed → Prop} {limit : Nat},
  Audit.Sampling.ErrorLaw support At limit →
    ∀ {ts : List Audit.Bits},
      (∀ (x : Audit.Bits), x ∈ ts → At (fun c => Audit.Sampling.eval c x ≠ truth x) 1) →
        At (fun c => ∃ x, x ∈ ts ∧ Audit.Sampling.eval c x ≠ truth x) ts.length
```

### 0858 · [Audit.Sampling.law_freeze](../MCSPAudit/SADistribution.lean#L31)

```lean
∀ {ids : Audit.Row} {A Ω : List Audit.Bits} {R r b : Nat}
  {At : (Audit.Sampling.Seed → Prop) → Nat → Prop} {support : Audit.Sampling.Seed → Prop}
  {inputs tests : List Audit.Bits} {js : List Audit.Spec.Test.Column} {s w d : Nat},
  Audit.Sampling.Plan ids inputs s R r b A tests →
    Audit.Sampling.Draws Ω ids inputs js s w d →
      0 < w →
        2 ≤ r →
          Audit.Sampling.ErrorLaw support At
              (Audit.Sampling.testBound (List.length ids) inputs.length s R r) →
            (∀ (x : Audit.Bits),
                Audit.X7.supported ids x →
                  At (fun c => Audit.Sampling.eval c x ≠ Audit.Sampling.mcsp ids inputs s x)
                    1) →
              ∃ c, support c ∧ Audit.Sampling.Frozen Ω A ids R r b w c
```

### 0859 · [Audit.Sampling.empirical](../MCSPAudit/SADistribution.lean#L51)

```lean
∀ {seeds : List Audit.Sampling.Seed} {limit m : Nat},
  limit * m < seeds.length →
    Audit.Sampling.ErrorLaw (fun c => c ∈ seeds) (Audit.Sampling.atMost seeds m) limit
```

## SADual

[Module](../MCSPAudit/SADual.lean) · 4 named theorems

### 0860 · [Audit.Sampling.inj_map](../MCSPAudit/SADual.lean#L9)

```lean
∀ {α β : Type} {f : α → β} {l : List α},
  l.Nodup → (∀ (x : α), x ∈ l → ∀ (y : α), y ∈ l → f x = f y → x = y) → (List.map f l).Nodup
```

### 0861 · [Audit.Sampling.unmap](../MCSPAudit/SADual.lean#L22)

```lean
∀ {α β : Type} {f : α → β} {l : List α},
  (List.map f l).Nodup → l.Nodup ∧ ∀ (x : α), x ∈ l → ∀ (y : α), y ∈ l → f x = f y → x = y
```

### 0862 · [Audit.Sampling.pick_ok](../MCSPAudit/SADual.lean#L42)

```lean
∀ {Ω : List Audit.Bits} {o : Audit.Bits} {y : Audit.Packing.Signal},
  Audit.Sampling.Has o Ω y →
    Audit.Spec.Test.Linear (Audit.Sampling.pick o Ω y) ∧
      Audit.Sampling.normalized o Ω (Audit.Sampling.pick o Ω y) = y
```

### 0863 · [Audit.Sampling.dual_exists](../MCSPAudit/SADual.lean#L51)

```lean
∀ {ids : Audit.Row} {Ω : List Audit.Bits} {r : Nat},
  List.Nodup ids →
    Audit.Spec.projects Ω ids r →
      2 ≤ r → ∀ (o : Audit.Bits), ∃ rest, Audit.Sampling.Dual Ω o (Audit.Spec.basis ids rest)
```

## SAEnd

[Module](../MCSPAudit/SAEnd.lean) · 1 named theorems

### 0864 · [Audit.Sampling.restricted_freeze](../MCSPAudit/SAEnd.lean#L9)

```lean
∀ {ids P : Audit.Row} {A Ω : List Audit.Bits} {R r b : Nat} {inputs tests : List Audit.Bits}
  {js : List Audit.Spec.Test.Column} {s w d : Nat},
  Audit.Sampling.Restricted Ω A tests ids P inputs js s R r b w d →
    List.Nodup ids →
      0 < w →
        2 ≤ r →
          ∀ {support : Audit.Sampling.Seed → Prop}
            {At : (Audit.Sampling.Seed → Prop) → Nat → Prop},
            Audit.Sampling.ErrorLaw support At
                (Audit.Sampling.budget (List.length ids) (2 ^ (b + 1)) R r) →
              (∀ (x : Audit.Bits),
                  Audit.X7.supported ids x →
                    At (fun c => Audit.Sampling.eval c x ≠ Audit.Sampling.mcsp ids inputs s x)
                      1) →
                ∃ c,
                  support c ∧
                    List.filter (Audit.Sampling.eval c) Ω = Ω ∧
                      Audit.Guards.Uniform (List.filter (Audit.Sampling.eval c) Ω) ∧
                        Audit.Sampling.Exact (List.filter (Audit.Sampling.eval c) Ω) ids w ∧
                          Audit.Packing.Sample Ω A c.fst (Audit.Repair.core c.fst c.snd) ids P
                              R b ∧
                            ∀ (v : Audit.Bits),
                              Audit.X7.Short ids r v →
                                ∃ x,
                                  Audit.Sampling.eval c (Audit.Program.add x v) ≠
                                    Audit.Sampling.eval c x
```

## SAFinite

[Module](../MCSPAudit/SAFinite.lean) · 1 named theorems

### 0865 · [Audit.Sampling.finite_gain](../MCSPAudit/SAFinite.lean#L9)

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
                ∀ (seeds : List Audit.Sampling.Seed) {e S : Nat},
                  Audit.Sampling.testBound (List.length ids) inputs.length s R r * e <
                      seeds.length →
                    (∀ (x : Audit.Bits),
                        Audit.X7.supported ids x →
                          List.countP
                              (fun c =>
                                Audit.Sampling.eval c x != Audit.Sampling.mcsp ids inputs s x)
                              seeds ≤
                            e) →
                      (∀ (c : Audit.Sampling.Seed), c ∈ seeds → c.snd.length ≤ S) →
                        (∀ (c : Audit.Sampling.Seed),
                            c ∈ seeds →
                              ∀ (g : Audit.Repair.Guesses),
                                (∀ (i : Nat), (g i).src ∈ ids) →
                                  List.flatMap Audit.Repair.addresses
                                      (Audit.Cut.prepared c.fst
                                        (Audit.Repair.core c.fst c.snd)
                                        (Audit.Repair.advice g) B) ⊆
                                    ids) →
                          2 ≤ R →
                            2 ≤ r →
                              2 * j ≤ r →
                                List.length ids < L ^ j →
                                  1 ≤ L →
                                    Audit.X7.Threshold (List.length ids) 0 b R B r L t H u
                                        (↑d) (Audit.Spec.mass (Audit.C8.columns G E v)) →
                                      2 * List.length ids + t < S
```

## SAFix

[Module](../MCSPAudit/SAFix.lean) · 5 named theorems

### 0866 · [Audit.Sampling.kept](../MCSPAudit/SAFix.lean#L14)

```lean
∀ {truth : Audit.Packing.Signal} {s : Audit.Sampling.Seed} {tests : List Audit.Bits}
  {seeds : List Audit.Sampling.Seed},
  s ∈ Audit.Sampling.keep truth tests seeds ↔
    s ∈ seeds ∧ ∀ (x : Audit.Bits), x ∈ tests → Audit.Sampling.eval s x = truth x
```

### 0867 · [Audit.Sampling.kept_bound](../MCSPAudit/SAFix.lean#L18)

```lean
∀ {truth : Audit.Packing.Signal} {m : Nat} (seeds : List Audit.Sampling.Seed)
  (tests : List Audit.Bits),
  (∀ (x : Audit.Bits),
      x ∈ tests → List.countP (fun s => Audit.Sampling.eval s x != truth x) seeds ≤ m) →
    seeds.length ≤ (Audit.Sampling.keep truth tests seeds).length + tests.length * m
```

### 0868 · [Audit.Sampling.independent](../MCSPAudit/SAFix.lean#L43)

```lean
∀ {α : Type} (seeds : List α) (ok : α → Bool) (Ω : List Audit.Bits)
  (event : Audit.Bits → Bool),
  List.countP event (List.flatMap (fun x => Ω) (List.filter ok seeds)) =
    (List.filter ok seeds).length * List.countP event Ω
```

### 0869 · [Audit.Sampling.unchanged](../MCSPAudit/SAFix.lean#L53)

```lean
∀ {Ω : List Audit.Bits} {truth : Audit.Packing.Signal} {tests : List Audit.Bits},
  (∀ (x : Audit.Bits), x ∈ Ω → x ∈ tests ∧ truth x = true) →
    ∀ {seeds : List Audit.Sampling.Seed} {s : Audit.Sampling.Seed},
      s ∈ Audit.Sampling.keep truth tests seeds → List.filter (Audit.Sampling.eval s) Ω = Ω
```

### 0870 · [Audit.Sampling.fixed](../MCSPAudit/SAFix.lean#L60)

```lean
∀ {ids P : Audit.Row} {A Ω : List Audit.Bits} {truth : Audit.Packing.Signal} {R r b : Nat}
  {tests : List Audit.Bits} {seeds : List Audit.Sampling.Seed} {s : Audit.Sampling.Seed},
  s ∈ Audit.Sampling.keep truth tests seeds →
    Audit.X7.Checks A tests truth ids P R r →
      List.Nodup ids →
        Ω ⊆ A →
          A.length < 2 ^ (b + 1) →
            (∀ (x : Audit.Bits),
                x ∈ Ω → ∀ (y : Audit.Bits), y ∈ Ω → ∀ (i : Nat), x i ≠ y i → i ∈ ids) →
              Audit.Guards.Uniform Ω →
                ∀ {w : Nat},
                  Audit.Spec.projects Ω ids w →
                    0 < w →
                      2 ≤ r →
                        List.filter (Audit.Sampling.eval s) Ω = Ω ∧
                          Audit.Guards.Uniform (List.filter (Audit.Sampling.eval s) Ω) ∧
                            Audit.Packing.Sample Ω A s.fst (Audit.Repair.core s.fst s.snd) ids
                                P R b ∧
                              ∀ (v : Audit.Bits),
                                Audit.X7.Short ids r v →
                                  ∃ x,
                                    Audit.Sampling.eval s (Audit.Program.add x v) ≠
                                      Audit.Sampling.eval s x
```

## SAFlip

[Module](../MCSPAudit/SAFlip.lean) · 3 named theorems

### 0871 · [Audit.Sampling.invol_perm](../MCSPAudit/SAFlip.lean#L7)

```lean
∀ {α : Type} (l : List α),
  l.Nodup →
    ∀ (f : α → α),
      (∀ (x : α), x ∈ l → f x ∈ l) → (∀ (x : α), x ∈ l → f (f x) = x) → (List.map f l).Perm l
```

### 0872 · [Audit.Sampling.twist](../MCSPAudit/SAFlip.lean#L34)

```lean
∀ {Ω : List Audit.Bits} {bs : List Audit.Packing.Signal} {o : Audit.Bits},
  Audit.Sampling.Dual Ω o bs →
    ∀ (i : Nat),
      ∃ π,
        (List.map π bs).Perm bs ∧
          ∀ (c : Audit.Packing.Signal),
            c ∈ bs →
              ∀ (x : Audit.Bits), x ∈ Ω → (π c x ^^ π c o) = (c x ^^ c o ^^ (x i ^^ o i))
```

### 0873 · [Audit.Sampling.dual_flip](../MCSPAudit/SAFlip.lean#L62)

```lean
∀ {Ω : List Audit.Bits} {bs : List Audit.Packing.Signal} {o : Audit.Bits},
  Audit.Sampling.Dual Ω o bs →
    ∀ (x : Audit.Bits),
      x ∈ Ω →
        ∀ (y : Audit.Bits),
          y ∈ Ω →
            x ≠ y →
              ∃ π,
                (List.map π bs).Perm bs ∧
                  ∀ (c : Audit.Packing.Signal),
                    c ∈ bs →
                      Audit.Spec.sign (π c x) * Audit.Spec.sign (π c y) =
                        -(Audit.Spec.sign (c x) * Audit.Spec.sign (c y))
```

## SAFrequency

[Module](../MCSPAudit/SAFrequency.lean) · 5 named theorems

### 0874 · [Audit.Sampling.literal_eval](../MCSPAudit/SAFrequency.lean#L13)

```lean
∀ (t : Audit.Bits) (i : Nat) (x : Audit.Bits),
  (Audit.Sampling.literalAt t i).eval x = (x i == t i)
```

### 0875 · [Audit.Sampling.exact_patterns](../MCSPAudit/SAFrequency.lean#L17)

```lean
∀ {ids : Audit.Row} {Ω : List Audit.Bits} {r : Nat},
  Audit.Guards.Uniform Ω → Audit.Spec.projects Ω ids r → Audit.Sampling.Exact Ω ids r
```

### 0876 · [Audit.Sampling.valid](../MCSPAudit/SAFrequency.lean#L40)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits} {s : Nat} {x : Audit.Bits},
  Audit.Sampling.mcsp ids inputs s x = true → Audit.X7.supported ids x
```

### 0877 · [Audit.Sampling.add_valid](../MCSPAudit/SAFrequency.lean#L44)

```lean
∀ {ids : Audit.Row} {x y : Audit.Bits},
  Audit.X7.supported ids x →
    Audit.X7.supported ids y → Audit.X7.supported ids (Audit.Program.add x y)
```

### 0878 · [Audit.Sampling.trim](../MCSPAudit/SAFrequency.lean#L52)

```lean
∀ {ids P : Audit.Row} {A : List Audit.Bits} {R r : Nat} {tests : List Audit.Bits} {s : Nat}
  {inputs : List Audit.Bits},
  Audit.X7.Checks A tests (Audit.Sampling.mcsp ids inputs s) ids P R r →
    ∃ l,
      Audit.X7.Checks A l (Audit.Sampling.mcsp ids inputs s) ids P R r ∧
        l.length ≤ tests.length ∧ ∀ (x : Audit.Bits), x ∈ l → Audit.X7.supported ids x
```

## SAHistory

[Module](../MCSPAudit/SAHistory.lean) · 3 named theorems

### 0879 · [Audit.Sampling.history](../MCSPAudit/SAHistory.lean#L18)

```lean
∀ {U V : Audit.Sampling.Bank} {k : Nat} {base l : List Audit.Bits},
  Audit.Sampling.Build U V k →
    Audit.Sampling.History base l →
      (∀ (x : Audit.Bits), U x → x ∈ l ++ base) →
        ∃ q,
          Audit.Sampling.History base q ∧
            q.length ≤ k + l.length ∧ ∀ (x : Audit.Bits), V x → x ∈ q ++ base
```

### 0880 · [Audit.Sampling.append_prog](../MCSPAudit/SAHistory.lean#L51)

```lean
∀ (base : List Audit.Bits) (p q : List Audit.Sampling.Token) (a : Audit.Sampling.State),
  Audit.Sampling.program base (p ++ q) a =
    Audit.Sampling.program base q (Audit.Sampling.program base p a)
```

### 0881 · [Audit.Sampling.reference](../MCSPAudit/SAHistory.lean#L61)

```lean
∀ {base l : List Audit.Bits} {x : Audit.Bits} {m : List Audit.Bits},
  m.Nodup → x ∈ m ++ base → Audit.Sampling.Encodes base l m x
```

## SAInner

[Module](../MCSPAudit/SAInner.lean) · 6 named theorems

### 0882 · [Audit.Sampling.Build.keep](../MCSPAudit/SAInner.lean#L23)

```lean
∀ {U V : Audit.Sampling.Bank} {k : Nat},
  Audit.Sampling.Build U V k → ∀ (x : Audit.Bits), U x → V x
```

### 0883 · [Audit.Sampling.Build.chain](../MCSPAudit/SAInner.lean#L29)

```lean
∀ {U V W : Audit.Sampling.Bank} {k s : Nat},
  Audit.Sampling.Build U V k → Audit.Sampling.Build V W s → Audit.Sampling.Build U W (s + k)
```

### 0884 · [Audit.Sampling.Build.extend](../MCSPAudit/SAInner.lean#L35)

```lean
∀ {U V : Audit.Sampling.Bank} {k s : Nat},
  Audit.Sampling.Build U V k → k ≤ s → Audit.Sampling.Build U V s
```

### 0885 · [Audit.Sampling.Build.move](../MCSPAudit/SAInner.lean#L45)

```lean
∀ {ids : Audit.Row} {U V W : Audit.Sampling.Bank} {k : Nat},
  Audit.Sampling.Build U V k →
    ∀ (f : Nat → Nat),
      Audit.Sampling.reindex ids f U W →
        ∃ Q, Audit.Sampling.Build W Q k ∧ Audit.Sampling.reindex ids f V Q
```

### 0886 · [Audit.Sampling.mcsp_zero](../MCSPAudit/SAInner.lean#L68)

```lean
∀ (ids : Audit.Row) (inputs : List Audit.Bits) (s : Nat),
  Audit.Sampling.mcsp ids inputs s Audit.Packing.zero = true
```

### 0887 · [Audit.Sampling.all_positive](../MCSPAudit/SAInner.lean#L72)

```lean
∀ {ids : Audit.Row},
  List.Nodup ids →
    ∀ (inputs : List Audit.Bits) (s : Nat),
      ∃ A, A.Nodup ∧ ∀ (x : Audit.Bits), x ∈ A ↔ Audit.Sampling.mcsp ids inputs s x = true
```

## SAMain

[Module](../MCSPAudit/SAMain.lean) · 2 named theorems

### 0888 · [Audit.Sampling.before_coins](../MCSPAudit/SAMain.lean#L12)

```lean
∀ {ids : Audit.Row} {r b : Nat} {β F : Type} {inputs : List Audit.Bits}
  {s k n w m h J M d : Nat} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F}
  {v : Fin m → Audit.Spec.Test.Column} {E : Audit.C8.Code (Fin m) β} {G : Audit.C8.Grid β},
  Audit.Sampling.Source ids inputs v k w K X →
    Audit.C8.Fast m h J M G E d →
      Audit.C8.Cost E n →
        Audit.Sampling.innerCost k n G.pts.length ≤ s →
          2 ≤ w →
            Audit.Sampling.countBound inputs.length s < 2 ^ (b + 1) →
              b * r < List.length ids →
                2 ≤ r →
                  ∀ (R : Nat),
                    ∃ Ω A tests,
                      Audit.Sampling.Draws Ω ids inputs (Audit.C8.columns G E v) s w d ∧
                        Audit.Sampling.Plan ids inputs s R r b A tests ∧
                          Audit.Sampling.Exact Ω ids w ∧
                            ∀ (seeds : List Audit.Sampling.Seed) (e : Nat),
                              (∀ (x : Audit.Bits),
                                  Audit.X7.supported ids x →
                                    List.countP
                                        (fun c =>
                                          Audit.Sampling.eval c x !=
                                            Audit.Sampling.mcsp ids inputs s x)
                                        seeds ≤
                                      e) →
                                Audit.Sampling.testBound (List.length ids) inputs.length s R
                                        r *
                                      e <
                                    seeds.length →
                                  have cs :=
                                    Audit.Sampling.keep (Audit.Sampling.mcsp ids inputs s)
                                      tests seeds;
                                  0 < cs.length ∧
                                    seeds.length ≤
                                        cs.length +
                                          Audit.Sampling.testBound (List.length ids)
                                              inputs.length s R r *
                                            e ∧
                                      (∀ (c : Audit.Sampling.Seed),
                                          c ∈ cs →
                                            c ∈ seeds ∧
                                              Audit.Sampling.Frozen Ω A ids R r b w c) ∧
                                        ∀ (event : Audit.Bits → Bool),
                                          List.countP event (List.flatMap (fun x => Ω) cs) =
                                            cs.length * List.countP event Ω
```

### 0889 · [Audit.Sampling.gain](../MCSPAudit/SAMain.lean#L31)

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
                ∀ {support : Audit.Sampling.Seed → Prop}
                  {At : (Audit.Sampling.Seed → Prop) → Nat → Prop} {S : Nat},
                  Audit.Sampling.ErrorLaw support At
                      (Audit.Sampling.testBound (List.length ids) inputs.length s R r) →
                    (∀ (x : Audit.Bits),
                        Audit.X7.supported ids x →
                          At
                            (fun c =>
                              Audit.Sampling.eval c x ≠ Audit.Sampling.mcsp ids inputs s x)
                            1) →
                      (∀ (c : Audit.Sampling.Seed), support c → c.snd.length ≤ S) →
                        (∀ (c : Audit.Sampling.Seed),
                            support c →
                              ∀ (g : Audit.Repair.Guesses),
                                (∀ (i : Nat), (g i).src ∈ ids) →
                                  List.flatMap Audit.Repair.addresses
                                      (Audit.Cut.prepared c.fst
                                        (Audit.Repair.core c.fst c.snd)
                                        (Audit.Repair.advice g) B) ⊆
                                    ids) →
                          2 ≤ R →
                            2 ≤ r →
                              2 * j ≤ r →
                                List.length ids < L ^ j →
                                  1 ≤ L →
                                    Audit.X7.Threshold (List.length ids) 0 b R B r L t H u
                                        (↑d) (Audit.Spec.mass (Audit.C8.columns G E v)) →
                                      2 * List.length ids + t < S
```

## SAMasks

[Module](../MCSPAudit/SAMasks.lean) · 2 named theorems

### 0890 · [Audit.Sampling.unique_list](../MCSPAudit/SAMasks.lean#L9)

```lean
∀ {α : Type} (l : List α) (p : α → Prop),
  (∀ (x : α), p x → x ∈ l) → ∃ s, s.Nodup ∧ ∀ (x : α), x ∈ s ↔ p x
```

### 0891 · [Audit.Sampling.enumeration](../MCSPAudit/SAMasks.lean#L21)

```lean
∀ {ids : Audit.Row},
  List.Nodup ids → ∃ Ω, Ω.Nodup ∧ ∀ (v : Audit.Bits), v ∈ Ω ↔ Audit.X7.supported ids v
```

## SAPatch

[Module](../MCSPAudit/SAPatch.lean) · 7 named theorems

### 0892 · [Audit.Sampling.slice_mem](../MCSPAudit/SAPatch.lean#L13)

```lean
∀ {A : List Audit.Bits} {x : Audit.Bits} {p : Audit.Bits → Prop},
  x ∈ Audit.Sampling.slice A p ↔ x ∈ A ∧ p x
```

### 0893 · [Audit.Sampling.multiplicity](../MCSPAudit/SAPatch.lean#L16)

```lean
∀ {P : Audit.Row} {L : List Audit.Bits},
  L.Nodup →
    (∀ (f : Audit.Bits), f ∈ L → Audit.X7.supported P f) →
      ∀ (Ω : List Audit.Bits) (x : Audit.Bits),
        (Audit.Sampling.slice L fun f => Audit.Sampling.linked P Ω f x).length ≤ Ω.length
```

### 0894 · [Audit.Sampling.count_slice](../MCSPAudit/SAPatch.lean#L32)

```lean
∀ (A : List Audit.Bits) (p : Audit.Bits → Prop),
  (Audit.Spec.sm A fun x => if p x then 1 else 0) = Audit.Spec.mass (Audit.Sampling.slice A p)
```

### 0895 · [Audit.Sampling.thin](../MCSPAudit/SAPatch.lean#L40)

```lean
∀ {P : Audit.Row} {A Ω : List Audit.Bits} {b : Nat} {L : List Audit.Bits},
  L.Nodup →
    (∀ (f : Audit.Bits), f ∈ L → Audit.X7.supported P f) →
      A.length * Ω.length < L.length * 2 ^ (b + 1) →
        ∃ f,
          f ∈ L ∧ (Audit.Sampling.slice A (Audit.Sampling.linked P Ω f)).length < 2 ^ (b + 1)
```

### 0896 · [Audit.Sampling.sums_count](../MCSPAudit/SAPatch.lean#L69)

```lean
∀ (l : List Audit.Bits), (Audit.Sampling.sums l).length = 2 ^ l.length
```

### 0897 · [Audit.Sampling.sums_mem](../MCSPAudit/SAPatch.lean#L74)

```lean
∀ {x : Audit.Bits} {l : List Audit.Bits}, Audit.Sampling.combo l x → x ∈ Audit.Sampling.sums l
```

### 0898 · [Audit.Sampling.draw_size](../MCSPAudit/SAPatch.lean#L83)

```lean
∀ {ids : Audit.Row} {Ω : List Audit.Bits} {js : List Audit.Spec.Test.Column}
  {inputs : List Audit.Bits} {s w d : Nat},
  Audit.Sampling.Draws Ω ids inputs js s w d → Ω.length ≤ 2 ^ (1 + 3 * js.length)
```

## SAPeriod

[Module](../MCSPAudit/SAPeriod.lean) · 2 named theorems

### 0899 · [Audit.Sampling.double_orbit](../MCSPAudit/SAPeriod.lean#L11)

```lean
∀ {ids : Audit.Row} {truth : Audit.Packing.Signal} {r k : Nat},
  (∀ (i : Nat),
      i ∈ ids →
        ∃ v, Audit.Sampling.Period truth v ∧ v i = true ∧ Audit.Packing.weight ids v ≤ r) →
    k * r < List.length ids →
      truth Audit.Packing.zero = true →
        ∃ l, l.Nodup ∧ l.length = 2 ^ (k + 1) ∧ ∀ (x : Audit.Bits), x ∈ l → truth x = true
```

### 0900 · [Audit.Sampling.no_period](../MCSPAudit/SAPeriod.lean#L64)

```lean
∀ {ids : Audit.Row} {A : List Audit.Bits} {truth : Audit.Packing.Signal} {r b : Nat},
  Audit.Sampling.Symmetric ids truth →
    truth Audit.Packing.zero = true →
      (∀ (x : Audit.Bits), truth x = true → x ∈ A) →
        A.length < 2 ^ (b + 1) →
          b * r < List.length ids →
            ∀ (v : Audit.Bits),
              Audit.X7.Short ids r v → ∃ x, truth (Audit.Program.add x v) ≠ truth x
```

## SAPlan

[Module](../MCSPAudit/SAPlan.lean) · 3 named theorems

### 0901 · [Audit.Sampling.make_plan](../MCSPAudit/SAPlan.lean#L18)

```lean
∀ {ids : Audit.Row} {r b : Nat} {inputs : List Audit.Bits} {s : Nat},
  Audit.Sampling.Addresses ids inputs →
    Audit.Sampling.countBound inputs.length s < 2 ^ (b + 1) →
      b * r < List.length ids →
        ∀ (R : Nat), ∃ A tests, Audit.Sampling.Plan ids inputs s R r b A tests
```

### 0902 · [Audit.Sampling.freeze](../MCSPAudit/SAPlan.lean#L42)

```lean
∀ {ids : Audit.Row} {A Ω : List Audit.Bits} {R r b : Nat} {inputs : List Audit.Bits}
  {s w d : Nat} {js : List Audit.Spec.Test.Column} {tests : List Audit.Bits},
  Audit.Sampling.Plan ids inputs s R r b A tests →
    Audit.Sampling.Draws Ω ids inputs js s w d →
      0 < w →
        2 ≤ r →
          ∀ {c : Audit.Sampling.Seed},
            (∀ (x : Audit.Bits),
                x ∈ tests → Audit.Sampling.eval c x = Audit.Sampling.mcsp ids inputs s x) →
              Audit.Sampling.Frozen Ω A ids R r b w c
```

### 0903 · [Audit.Sampling.finite_coins](../MCSPAudit/SAPlan.lean#L51)

```lean
∀ {ids : Audit.Row} {A Ω : List Audit.Bits} {R r b : Nat} {inputs : List Audit.Bits}
  {s w d : Nat} {js : List Audit.Spec.Test.Column} {tests : List Audit.Bits},
  Audit.Sampling.Plan ids inputs s R r b A tests →
    Audit.Sampling.Draws Ω ids inputs js s w d →
      0 < w →
        2 ≤ r →
          ∀ {m : Nat} (seeds : List Audit.Sampling.Seed),
            (∀ (x : Audit.Bits),
                Audit.X7.supported ids x →
                  List.countP
                      (fun c => Audit.Sampling.eval c x != Audit.Sampling.mcsp ids inputs s x)
                      seeds ≤
                    m) →
              Audit.Sampling.testBound (List.length ids) inputs.length s R r * m <
                  seeds.length →
                have cs := Audit.Sampling.keep (Audit.Sampling.mcsp ids inputs s) tests seeds;
                0 < cs.length ∧
                  seeds.length ≤
                      cs.length +
                        Audit.Sampling.testBound (List.length ids) inputs.length s R r * m ∧
                    (∀ (c : Audit.Sampling.Seed),
                        c ∈ cs → c ∈ seeds ∧ Audit.Sampling.Frozen Ω A ids R r b w c) ∧
                      ∀ (event : Audit.Bits → Bool),
                        List.countP event (List.flatMap (fun x => Ω) cs) =
                          cs.length * List.countP event Ω
```

## SASerialize

[Module](../MCSPAudit/SASerialize.lean) · 2 named theorems

### 0904 · [Audit.Sampling.serialize](../MCSPAudit/SASerialize.lean#L9)

```lean
∀ {base l : List Audit.Bits},
  Audit.Sampling.History base l →
    ∀ {x : Audit.Bits},
      x ∈ l ++ base → ∀ {m : List Audit.Bits}, m.Nodup → Audit.Sampling.Encodes base l m x
```

### 0905 · [Audit.Sampling.description](../MCSPAudit/SASerialize.lean#L52)

```lean
∀ {ids : Audit.Row} {x : Audit.Bits} {inputs : List Audit.Bits} {s : Nat},
  Audit.Sampling.Yes ids inputs s x →
    ∃ p v,
      p.length ≤ 2 * s + 1 ∧
        List.length v ≤ s + 1 ∧
          List.countP Option.isSome p ≤ s ∧
            (∀ (i : Nat), i ∈ v → i < s + (Audit.Sampling.start inputs).length) ∧
              Audit.Sampling.clamp ids
                  (Audit.Sampling.unpack (Audit.Sampling.start inputs) p v) =
                x
```

## SASpace

[Module](../MCSPAudit/SASpace.lean) · 8 named theorems

### 0906 · [Audit.Sampling.add_back](../MCSPAudit/SASpace.lean#L7)

```lean
∀ (x v : Audit.Bits), Audit.Program.add x (Audit.Program.add x v) = v
```

### 0907 · [Audit.Sampling.plus_zero](../MCSPAudit/SASpace.lean#L10)

```lean
∀ (x : Audit.Bits), Audit.Program.add x Audit.Packing.zero = x
```

### 0908 · [Audit.Sampling.span_off](../MCSPAudit/SASpace.lean#L12)

```lean
∀ {ids : Audit.Row} {js : List Audit.Spec.Test.Column} {x : Audit.Bits},
  Audit.C8.Span ids js x → ∀ (i : Nat), ¬i ∈ ids → x i = false
```

### 0909 · [Audit.Sampling.coset_exists](../MCSPAudit/SASpace.lean#L18)

```lean
∀ (ids : Audit.Row),
  List.Nodup ids →
    ∀ (js : List Audit.Spec.Test.Column) (o : Audit.Bits),
      ∃ Ω, Ω.Nodup ∧ Audit.C8.Projection.Coset Ω ids js o
```

### 0910 · [Audit.Sampling.domain](../MCSPAudit/SASpace.lean#L27)

```lean
∀ {ids : Audit.Row} {Ω : List Audit.Bits} {js : List Audit.Spec.Test.Column} {o : Audit.Bits},
  Audit.C8.Projection.Coset Ω ids js o →
    ∀ (x : Audit.Bits), x ∈ Ω → ∀ (y : Audit.Bits), y ∈ Ω → ∀ (i : Nat), x i ≠ y i → i ∈ ids
```

### 0911 · [Audit.Sampling.mem_base](../MCSPAudit/SASpace.lean#L35)

```lean
∀ {ids : Audit.Row} {Ω : List Audit.Bits} {js : List Audit.Spec.Test.Column} {o : Audit.Bits},
  Audit.C8.Projection.Coset Ω ids js o → o ∈ Ω
```

### 0912 · [Audit.Sampling.norm_eq](../MCSPAudit/SASpace.lean#L43)

```lean
∀ {Ω : List Audit.Bits} {o : Audit.Bits} {c d : Audit.Packing.Signal},
  Audit.Sampling.normalized o Ω c = Audit.Sampling.normalized o Ω d ↔
    ∀ (x : Audit.Bits), x ∈ Ω → (c x ^^ c o) = (d x ^^ d o)
```

### 0913 · [Audit.Sampling.finite_patterns](../MCSPAudit/SASpace.lean#L49)

```lean
∀ (xs : List Audit.Bits),
  ∃ l, ∀ (f : Audit.Packing.Signal), (∀ (x : Audit.Bits), ¬x ∈ xs → f x = false) → f ∈ l
```

## SASupport

[Module](../MCSPAudit/SASupport.lean) · 6 named theorems

### 0914 · [Audit.Sampling.empty_sum](../MCSPAudit/SASupport.lean#L11)

```lean
∀ (l : List Audit.Bits), Audit.Sampling.combo l Audit.Packing.zero
```

### 0915 · [Audit.Sampling.term](../MCSPAudit/SASupport.lean#L16)

```lean
∀ {l : List Audit.Bits} {x : Audit.Bits}, x ∈ l → Audit.Sampling.combo l x
```

### 0916 · [Audit.Sampling.combine](../MCSPAudit/SASupport.lean#L24)

```lean
∀ {l : List Audit.Bits} {x y : Audit.Bits},
  Audit.Sampling.combo l x →
    Audit.Sampling.combo l y → Audit.Sampling.combo l (Audit.Program.add x y)
```

### 0917 · [Audit.Sampling.express](../MCSPAudit/SASupport.lean#L45)

```lean
∀ {ids : Audit.Row} {js : List Audit.Spec.Test.Column} {x : Audit.Bits},
  Audit.C8.Span ids js x → Audit.Sampling.combo (Audit.Sampling.terms ids js) x
```

### 0918 · [Audit.Sampling.compute](../MCSPAudit/SASupport.lean#L55)

```lean
∀ {ids : Audit.Row} {U : Audit.Sampling.Bank} {x : Audit.Bits} {l : List Audit.Bits},
  U Audit.Packing.zero →
    (∀ (t : Audit.Bits), t ∈ l → Audit.Sampling.available U ids t) →
      Audit.Sampling.combo l x →
        ∃ V, Audit.Sampling.Build U V l.length ∧ Audit.Sampling.available V ids x
```

### 0919 · [Audit.Sampling.assemble](../MCSPAudit/SASupport.lean#L74)

```lean
∀ {ids : Audit.Row} {U : Audit.Sampling.Bank} {js : List Audit.Spec.Test.Column}
  {x : Audit.Bits},
  U Audit.Packing.zero →
    (U fun x => true) →
      (∀ (j : Audit.Spec.Test.Column), j ∈ js → U j.a ∧ U j.b) →
        Audit.C8.Span ids js x →
          ∃ V, Audit.Sampling.Build U V (4 * js.length + 1) ∧ Audit.Sampling.available V ids x
```

## SASymmetry

[Module](../MCSPAudit/SASymmetry.lean) · 2 named theorems

### 0920 · [Audit.Sampling.translate](../MCSPAudit/SASymmetry.lean#L9)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits} {s : Nat} {f : Nat → Nat},
  (∀ (i : Nat), f i ∈ ids ↔ i ∈ ids) →
    (∀ (a : Audit.Bits), a ∈ inputs → ∃ t, ∀ (i : Nat), i ∈ ids → a (f i) = (a i ^^ t)) →
      ∀ {x : Audit.Bits},
        Audit.Sampling.Yes ids inputs s x → Audit.Sampling.Yes ids inputs s (x ∘ f)
```

### 0921 · [Audit.Sampling.symmetric](../MCSPAudit/SASymmetry.lean#L33)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits},
  Audit.Sampling.Addresses ids inputs →
    ∀ (s : Nat), Audit.Sampling.Symmetric ids (Audit.Sampling.mcsp ids inputs s)
```

## SATable

[Module](../MCSPAudit/SATable.lean) · 3 named theorems

### 0922 · [Audit.Sampling.only_one](../MCSPAudit/SATable.lean#L10)

```lean
∀ {α : Type} {l : List α},
  l.Nodup →
    ∀ {x : α},
      x ∈ l → ∀ (f : α → Int), (∀ (y : α), y ∈ l → y ≠ x → f y = 0) → Audit.Spec.sm l f = f x
```

### 0923 · [Audit.Sampling.dual_size](../MCSPAudit/SATable.lean#L20)

```lean
∀ {Ω : List Audit.Bits} {bs : List Audit.Packing.Signal} {o : Audit.Bits},
  Ω.Nodup →
    o ∈ Ω →
      Audit.Guards.Uniform Ω →
        Audit.Sampling.Dual Ω o bs → Audit.Spec.mass bs = Audit.Spec.mass Ω
```

### 0924 · [Audit.Sampling.chars](../MCSPAudit/SATable.lean#L57)

```lean
∀ {ids : Audit.Row} {Ω : List Audit.Bits} {r : Nat} {o : Audit.Bits}
  {js : List Audit.Spec.Test.Column},
  Audit.C8.Projection.Coset Ω ids js o →
    Ω.Nodup →
      List.Nodup ids →
        Audit.Spec.projects Ω ids r →
          2 ≤ r →
            ∃ rest,
              Audit.Spec.Table Ω (Audit.Spec.basis ids rest) ∧
                ∀ (c : Audit.Packing.Signal), c ∈ rest → Audit.Spec.Test.Linear c
```

## SATranslate

[Module](../MCSPAudit/SATranslate.lean) · 2 named theorems

### 0925 · [Audit.Sampling.xor_cost](../MCSPAudit/SATranslate.lean#L9)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits} {s a c : Nat} {x y : Audit.Bits},
  Audit.Sampling.Yes ids inputs a x →
    Audit.Sampling.Yes ids inputs c y →
      a + c + 1 ≤ s → Audit.Sampling.Yes ids inputs s (Audit.Program.add x y)
```

### 0926 · [Audit.Sampling.translated_plan](../MCSPAudit/SATranslate.lean#L37)

```lean
∀ {ids P : Audit.Row} {r b : Nat} {inputs : List Audit.Bits} {s a : Nat} {β F : Type}
  {k n w m h J M d g : Nat} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F}
  {v : Fin m → Audit.Spec.Test.Column} {E : Audit.C8.Code (Fin m) β} {G : Audit.C8.Grid β},
  Audit.Sampling.Source ids inputs v k w K X →
    Audit.C8.Fast m h J M G E d →
      Audit.C8.Cost E n →
        a + Audit.Sampling.innerCost k n G.pts.length + 1 ≤ s →
          2 ≤ w →
            Audit.Sampling.countBound inputs.length s < 2 ^ (g + 1) →
              g * r < List.length ids →
                ∀ {L : List Audit.Bits},
                  L.Nodup →
                    (∀ (x : Audit.Bits), x ∈ L → Audit.X7.supported P x) →
                      (∀ (x : Audit.Bits), x ∈ L → Audit.Sampling.Yes ids inputs a x) →
                        Audit.Sampling.countBound inputs.length s *
                              2 ^ (1 + 3 * G.pts.length) <
                            L.length * 2 ^ (b + 1) →
                          ∀ (R : Nat),
                            ∃ Ω A tests,
                              Audit.Sampling.Restricted Ω A tests ids P inputs
                                (Audit.C8.columns G E v) s R r b w d
```
