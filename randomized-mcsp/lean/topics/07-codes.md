# 07 · Product codes and encoder cost

[Catalogue](README.md) · [Guide](../README.md) · [Start in CodeEnd](../MCSPAudit/CodeEnd.lean)

19 modules · 87 theorems · Draft 8

Turn square distance and an encoding budget into data for the spectral argument.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[CodeBasic](#codebasic) · [CodeChange](#codechange) · [CodeColumns](#codecolumns) · [CodeCost](#codecost) · [CodeEnd](#codeend) · [CodeExample](#codeexample) · [CodeFamily](#codefamily) · [CodeFilter](#codefilter) · [CodeGap](#codegap) · [CodeInner](#codeinner) · [CodeOuter](#codeouter) · [CodePad](#codepad) · [CodePair](#codepair) · [CodePlaces](#codeplaces) · [CodePower](#codepower) · [CodeSpan](#codespan) · [CodeTensor](#codetensor) · [CodeTower](#codetower) · [Systematic](#systematic)

## CodeBasic

[Module](../MCSPAudit/CodeBasic.lean) · 6 named theorems

### 0556 · [Audit.C8.image_space](../MCSPAudit/CodeBasic.lean#L38)

```lean
∀ {α β : Type} (E : Audit.C8.Code α β), Audit.C8.Space (Audit.C8.image E)
```

### 0557 · [Audit.C8.square_mono](../MCSPAudit/CodeBasic.lean#L43)

```lean
∀ {β : Type} {C S : Audit.C8.Vec β → Prop},
  (∀ (x : Audit.C8.Vec β), C x → S x) →
    ∀ {x : Audit.C8.Vec β}, Audit.C8.Square C x → Audit.C8.Square S x
```

### 0558 · [Audit.C8.apart_sub](../MCSPAudit/CodeBasic.lean#L50)

```lean
∀ {β : Type} {ys : List β} {C S : Audit.C8.Vec β → Prop} {D : Nat},
  Audit.C8.Apart ys S D → (∀ (x : Audit.C8.Vec β), C x → S x) → Audit.C8.Apart ys C D
```

### 0559 · [Audit.C8.map_nd](../MCSPAudit/CodeBasic.lean#L53)

```lean
∀ {α β : Type} {l : List α},
  l.Nodup → ∀ (f : α → β), (∀ (x y : α), f x = f y → x = y) → (List.map f l).Nodup
```

### 0560 · [Audit.C8.cross_nd](../MCSPAudit/CodeBasic.lean#L84)

```lean
∀ {α β : Type} {xs : List α} {ys : List β},
  xs.Nodup → ys.Nodup → (List.flatMap (fun x => List.map (fun y => (x, y)) ys) xs).Nodup
```

### 0561 · [Audit.C8.cross_size](../MCSPAudit/CodeBasic.lean#L104)

```lean
∀ {α β : Type} (A : Audit.C8.Grid α) (B : Audit.C8.Grid β),
  (Audit.C8.cross A B).pts.length = A.pts.length * B.pts.length
```

## CodeChange

[Module](../MCSPAudit/CodeChange.lean) · 4 named theorems

### 0562 · [Audit.C8.Inner.undo](../MCSPAudit/CodeChange.lean#L8)

```lean
∀ (p : Audit.C8.Inner.Op) (x : Audit.C8.Inner.Block),
  Audit.C8.Inner.step p (Audit.C8.Inner.step p x) = x
```

### 0563 · [Audit.C8.Inner.run_zero](../MCSPAudit/CodeChange.lean#L18)

```lean
∀ (l : List Audit.C8.Inner.Op), Audit.C8.Inner.run l Audit.C8.nilV = Audit.C8.nilV
```

### 0564 · [Audit.C8.Inner.run_lin](../MCSPAudit/CodeChange.lean#L25)

```lean
∀ (l : List Audit.C8.Inner.Op) (x y : Audit.C8.Inner.Block),
  Audit.C8.Inner.run l (Audit.C8.add x y) =
    Audit.C8.add (Audit.C8.Inner.run l x) (Audit.C8.Inner.run l y)
```

### 0565 · [Audit.C8.Inner.run_inj](../MCSPAudit/CodeChange.lean#L38)

```lean
∀ (l : List Audit.C8.Inner.Op) (x y : Audit.C8.Inner.Block),
  Audit.C8.Inner.run l x = Audit.C8.Inner.run l y → x = y
```

## CodeColumns

[Module](../MCSPAudit/CodeColumns.lean) · 5 named theorems

### 0566 · [Audit.C8.recover](../MCSPAudit/CodeColumns.lean#L11)

```lean
∀ {α β : Type} (E : Audit.C8.Code α β) (v : α → Audit.Spec.Test.Column) (i : α),
  Audit.C8.col E v (E.tap i) = v i
```

### 0567 · [Audit.C8.weight_map](../MCSPAudit/CodeColumns.lean#L14)

```lean
∀ {β : Type} (l : List β) (f : β → Audit.Spec.Test.Column) (x : Audit.Spec.Test.Word),
  Audit.Spec.Test.weight (List.map f l) x = ↑(List.countP (fun i => x (f i)) l)
```

### 0568 · [Audit.C8.square_code](../MCSPAudit/CodeColumns.lean#L23)

```lean
∀ {α β : Type} {E : Audit.C8.Code α β} {B : Audit.C8.Grid β} {d : Nat},
  Audit.C8.Apart B.pts (Audit.C8.image E) d →
    ∀ (ids : Audit.Row) (v : α → Audit.Spec.Test.Column),
      Audit.Spec.Test.SquareCode ids (Audit.C8.columns B E v) (↑d)
        (Audit.C8.pull (Audit.C8.col E v) (Audit.C8.image E))
        (Audit.C8.pull (Audit.C8.col E v) (Audit.C8.Square (Audit.C8.image E)))
```

### 0569 · [Audit.C8.built_mono](../MCSPAudit/CodeColumns.lean#L38)

```lean
∀ {ids : Audit.Row} {js ks : List Audit.Spec.Test.Column} {inputs : List Audit.Bits}
  {x : Audit.Bits},
  js ⊆ ks → Audit.Spec.Test.Built ids js inputs x → Audit.Spec.Test.Built ids ks inputs x
```

### 0570 · [Audit.C8.source_span](../MCSPAudit/CodeColumns.lean#L46)

```lean
∀ {α β : Type} (A : Audit.C8.Grid α) (B : Audit.C8.Grid β) (E : Audit.C8.Code α β)
  (v : α → Audit.Spec.Test.Column) {Ω : List Audit.Bits} {ids : List Nat}
  {inputs : List Audit.Bits},
  Audit.Spec.Test.Generator Ω ids (List.map v A.pts) inputs →
    Audit.Spec.Test.Generator Ω ids (Audit.C8.columns B E v) inputs
```

## CodeCost

[Module](../MCSPAudit/CodeCost.lean) · 8 named theorems

### 0571 · [Audit.C8.idle](../MCSPAudit/CodeCost.lean#L15)

```lean
∀ (P : Audit.C8.Pool), Audit.C8.Run P P 0
```

### 0572 · [Audit.C8.Run.thenRun](../MCSPAudit/CodeCost.lean#L16)

```lean
∀ {P Q W : Audit.C8.Pool} {n m : Nat},
  Audit.C8.Run P Q n → Audit.C8.Run Q W m → Audit.C8.Run P W (n + m)
```

### 0573 · [Audit.C8.Run.pad](../MCSPAudit/CodeCost.lean#L21)

```lean
∀ {P Q : Audit.C8.Pool} {n m : Nat}, Audit.C8.Run P Q n → n ≤ m → Audit.C8.Run P Q m
```

### 0574 · [Audit.C8.parallel](../MCSPAudit/CodeCost.lean#L31)

```lean
∀ {α β : Type} {P : Audit.C8.Pool} {n : Nat} (A : Audit.C8.Grid α)
  (task : α → β → Audit.Packing.Signal),
  (∀ (Q : Audit.C8.Pool),
      (∀ (f : Audit.Packing.Signal), P f → Q f) →
        ∀ (i : α), ∃ W, Audit.C8.Run Q W n ∧ Audit.C8.Holds W (task i)) →
    ∃ W, Audit.C8.Run P W (A.pts.length * n) ∧ ∀ (i : α), Audit.C8.Holds W (task i)
```

### 0575 · [Audit.C8.linear_cost](../MCSPAudit/CodeCost.lean#L50)

```lean
∀ {α : Type} {P : Audit.C8.Pool},
  P Audit.X7.blank →
    ∀ (x : α → Audit.Packing.Signal),
      Audit.C8.Holds P x →
        ∀ (a : Audit.C8.Vec α) (l : List α),
          ∃ Q, Audit.C8.Run P Q l.length ∧ Q fun w => Audit.C8.dot l a fun i => x i w
```

### 0576 · [Audit.C8.dense](../MCSPAudit/CodeCost.lean#L68)

```lean
∀ {α β : Type} (E : Audit.C8.Code α β) (A : Audit.C8.Grid α) (B : Audit.C8.Grid β),
  Audit.C8.Cost E (B.pts.length * A.pts.length)
```

### 0577 · [Audit.C8.tensor_cost](../MCSPAudit/CodeCost.lean#L79)

```lean
∀ {α β γ δ : Type} {n m : Nat} (B : Audit.C8.Grid β) (C : Audit.C8.Grid γ)
  {E : Audit.C8.Code α β} {F : Audit.C8.Code γ δ},
  Audit.C8.Cost E n →
    Audit.C8.Cost F m →
      Audit.C8.Cost (Audit.C8.tensor E F) (C.pts.length * n + B.pts.length * m)
```

### 0578 · [Audit.C8.as_circuit](../MCSPAudit/CodeCost.lean#L91)

```lean
∀ {α β : Type} {n : Nat} {E : Audit.C8.Code α β},
  Audit.C8.Cost E n →
    ∀ (B : Audit.C8.Grid β) (ids : Audit.Row) (x : α → Audit.Packing.Signal),
      Audit.C8.Holds (Audit.X7.Base ids) x →
        Audit.X7.Circuit ids n (List.map (Audit.C8.batchOut E x) B.pts)
```

## CodeEnd

[Module](../MCSPAudit/CodeEnd.lean) · 4 named theorems

### 0579 · [Audit.C8.pipeline](../MCSPAudit/CodeEnd.lean#L10)

```lean
∀ {m h : Nat} {P g : Nat → Nat} {d₀ : Nat},
  Audit.C8.Tower P g d₀ →
    Audit.C8.Proposition15 P g →
      1 ≤ m →
        1 ≤ h →
          have K := 45 * (P 0 + 20 * d₀);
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
                              (Audit.Spec.Test.noise ids (Audit.C8.columns B E v)) (48 * ↑d) ∧
                            ∀ (u : Audit.Packing.Signal),
                              have ns := Audit.Spec.Test.noise ids (Audit.C8.columns B E v);
                              3 * Audit.Spec.mass ns *
                                  (Audit.Spec.mass Ω ^ 2 -
                                    Audit.Spec.energy ids (Audit.Spec.coef Ω u)) ≤
                                4 * ↑(810 ^ h) *
                                  (Audit.Spec.mass ns * Audit.Spec.mass Ω ^ 2 +
                                    2 * Audit.Spec.mass Ω * Audit.Spec.corr Ω ns u)
```

### 0580 · [Audit.C8.via_outer](../MCSPAudit/CodeEnd.lean#L27)

```lean
∀ {m h : Nat} {P g : Nat → Nat} {d₀ : Nat},
  Audit.C8.Tower P g d₀ →
    ∀ (l : List Audit.C8.Inner.Op),
      Audit.C8.Inner.Evaluations P g (Audit.C8.Inner.mix l) →
        1 ≤ m →
          1 ≤ h →
            ∃ β B E d,
              Audit.C8.Fast m h (45 * (P 0 + 20 * d₀)) 810 B E d ∧
                ∀ (v : Fin m → Audit.Spec.Test.Column) (ids : Audit.Row)
                  (inputs Ω : List Audit.Bits),
                  Audit.C8.Ready ids inputs (Audit.C8.finGrid m) v →
                    Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
                      Audit.Spec.Spectrum Ω ids
                        (Audit.Spec.Test.noise ids (Audit.C8.columns B E v)) (48 * ↑d)
```

### 0581 · [Audit.C8.tower_to_spectrum](../MCSPAudit/CodeEnd.lean#L39)

```lean
∀ {P g : Nat → Nat} {d₀ : Nat} {b : Audit.C8.Inner.Product9},
  Audit.C8.Asymptotic P g d₀ →
    Audit.C8.Inner.FilteredTower P g b →
      ∀ (l : List Audit.C8.Inner.Op),
        Audit.C8.Inner.mix l = Audit.C8.Inner.polar b →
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

### 0582 · [Audit.C8.example_spectrum](../MCSPAudit/CodeEnd.lean#L55)

```lean
∀ {v : Fin 3 → Audit.Spec.Test.Column} {ids : Audit.Row} {inputs Ω : List Audit.Bits},
  Audit.C8.Ready ids inputs (Audit.C8.finGrid 3) v →
    Audit.C8.SampleSpace Ω ids
        (Audit.C8.columns (Audit.C8.finGrid 7) Audit.C8.Example.simplex v) inputs →
      Audit.Spec.Spectrum Ω ids
        (Audit.Spec.Test.noise ids
          (Audit.C8.columns (Audit.C8.finGrid 7) Audit.C8.Example.simplex v))
        96
```

## CodeExample

[Module](../MCSPAudit/CodeExample.lean) · 8 named theorems

### 0583 · [Audit.C8.Example.row_lin](../MCSPAudit/CodeExample.lean#L15)

```lean
∀ (a b c d e f : Bool) (i : Fin 7),
  Audit.C8.Example.row (a ^^ d) (b ^^ e) (c ^^ f) i =
    (Audit.C8.Example.row a b c i ^^ Audit.C8.Example.row d e f i)
```

### 0584 · [Audit.C8.Example.parity_add](../MCSPAudit/CodeExample.lean#L32)

```lean
∀ {α : Type} (x y : Audit.C8.Vec α) (l : List α),
  Audit.C8.Example.parity (Audit.C8.add x y) l =
    (Audit.C8.Example.parity x l ^^ Audit.C8.Example.parity y l)
```

### 0585 · [Audit.C8.Example.parity_count](../MCSPAudit/CodeExample.lean#L41)

```lean
∀ {α : Type} (x : Audit.C8.Vec α) (l : List α),
  Audit.C8.Example.parity x l = decide (List.countP x l % 2 = 1)
```

### 0586 · [Audit.C8.Example.even_product](../MCSPAudit/CodeExample.lean#L53)

```lean
∀ (a b c d e f : Bool),
  Audit.C8.Example.parity
      (Audit.C8.prodV (Audit.C8.Example.row a b c) (Audit.C8.Example.row d e f))
      (Audit.C8.finGrid 7).pts =
    false
```

### 0587 · [Audit.C8.Example.even_square](../MCSPAudit/CodeExample.lean#L56)

```lean
∀ {x : Audit.C8.Vec (Fin 7)},
  Audit.C8.Square (Audit.C8.image Audit.C8.Example.simplex) x →
    Audit.C8.Example.parity x (Audit.C8.finGrid 7).pts = false
```

### 0588 · [Audit.C8.Example.distance](../MCSPAudit/CodeExample.lean#L66)

```lean
Audit.C8.Apart (Audit.C8.finGrid 7).pts (Audit.C8.image Audit.C8.Example.simplex) 2
```

### 0589 · [Audit.C8.Example.example_array](../MCSPAudit/CodeExample.lean#L74)

```lean
∀ {h m : Nat},
  1 ≤ h →
    m ≤ 3 ^ h →
      ∃ δ T G,
        T.pts.length = 7 ^ h ∧
          Audit.C8.Apart T.pts (Audit.C8.image G) (2 ^ h) ∧ Audit.C8.Cost G (h * 3 * 7 ^ h)
```

### 0590 · [Audit.C8.Example.instance_fast](../MCSPAudit/CodeExample.lean#L79)

```lean
Audit.C8.Fast 3 1 3 4 (Audit.C8.finGrid 7) Audit.C8.Example.simplex 2
```

## CodeFamily

[Module](../MCSPAudit/CodeFamily.lean) · 3 named theorems

### 0591 · [Audit.C8.fast](../MCSPAudit/CodeFamily.lean#L14)

```lean
∀ {m h K M : Nat},
  Audit.C8.LinearLength K M → 1 ≤ m → 1 ≤ h → ∃ β B E d, Audit.C8.Fast m h K M B E d
```

### 0592 · [Audit.C8.section_eight](../MCSPAudit/CodeFamily.lean#L29)

```lean
∀ {m h : Nat} {P g : Nat → Nat} {d₀ : Nat},
  Audit.C8.Tower P g d₀ →
    Audit.C8.Proposition15 P g →
      1 ≤ m → 1 ≤ h → ∃ β B E d, Audit.C8.Fast m h (45 * (P 0 + 20 * d₀)) 810 B E d
```

### 0593 · [Audit.C8.fast_bound](../MCSPAudit/CodeFamily.lean#L35)

```lean
∀ {m h K M : Nat} {β : Type} {B : Audit.C8.Grid β} {E : Audit.C8.Code (Fin m) β} {d : Nat},
  Audit.C8.Fast m h K M B E d →
    ∃ s, Audit.C8.Cost E s ∧ s ^ h ≤ (2 * h * (2 * K) ^ h) ^ h * m ^ (h + 1)
```

## CodeFilter

[Module](../MCSPAudit/CodeFilter.lean) · 4 named theorems

### 0594 · [Audit.C8.Inner.layers_power](../MCSPAudit/CodeFilter.lean#L28)

```lean
∀ {β : Type} {B : Audit.C8.Grid β} {g : Nat} {b : Audit.C8.Inner.Product9}
  (D : Audit.C8.Inner.Layers B g b) {a : Nat} {x : Audit.C8.Inner.Outer β},
  D.L a x → ∀ (t : Nat), D.L (2 ^ t * a) (Audit.C8.Inner.power b t x)
```

### 0595 · [Audit.C8.Inner.layers_polar](../MCSPAudit/CodeFilter.lean#L36)

```lean
∀ {β : Type} {B : Audit.C8.Grid β} {g : Nat} {b : Audit.C8.Inner.Product9}
  (D : Audit.C8.Inner.Layers B g b) {a : Nat} {x y : Audit.C8.Inner.Outer β},
  D.L a x →
    D.L a y →
      ∀ (t : Fin 5), D.L (17 * a) (Audit.C8.Inner.twist (Audit.C8.Inner.polar b t) x y)
```

### 0596 · [Audit.C8.Inner.evaluations](../MCSPAudit/CodeFilter.lean#L57)

```lean
∀ {b : Audit.C8.Inner.Product9} {P G : Nat → Nat},
  Audit.C8.Inner.FilteredTower P G b → Audit.C8.Inner.Evaluations P G (Audit.C8.Inner.polar b)
```

### 0597 · [Audit.C8.Inner.from_layers](../MCSPAudit/CodeFilter.lean#L65)

```lean
∀ {b : Audit.C8.Inner.Product9} {P G : Nat → Nat},
  Audit.C8.Inner.FilteredTower P G b →
    ∀ (l : List Audit.C8.Inner.Op),
      Audit.C8.Inner.mix l = Audit.C8.Inner.polar b → Audit.C8.Proposition15 P G
```

## CodeGap

[Module](../MCSPAudit/CodeGap.lean) · 4 named theorems

### 0598 · [Audit.C8.from_code](../MCSPAudit/CodeGap.lean#L15)

```lean
∀ {α β : Type} {ids : Audit.Row} {inputs Ω : List Audit.Bits} {A : Audit.C8.Grid α}
  {v : α → Audit.Spec.Test.Column} {B : Audit.C8.Grid β} {E : Audit.C8.Code α β} {d : Nat},
  Audit.C8.Ready ids inputs A v →
    Audit.C8.Apart B.pts (Audit.C8.image E) d →
      0 < d →
        d ≤ B.pts.length →
          Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
            Audit.Spec.Test.Data Ω ids (Audit.C8.columns B E v) ↑d
```

### 0599 · [Audit.C8.coupling](../MCSPAudit/CodeGap.lean#L30)

```lean
∀ {β : Type} {ids : Audit.Row} {inputs Ω : List Audit.Bits} {m h K M d : Nat}
  {B : Audit.C8.Grid β} {E : Audit.C8.Code (Fin m) β} {v : Fin m → Audit.Spec.Test.Column},
  Audit.C8.Fast m h K M B E d →
    Audit.C8.Ready ids inputs (Audit.C8.finGrid m) v →
      Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
        Audit.Spec.Spectrum Ω ids (Audit.Spec.Test.noise ids (Audit.C8.columns B E v))
          (48 * ↑d)
```

### 0600 · [Audit.C8.spectral_gap](../MCSPAudit/CodeGap.lean#L35)

```lean
∀ {β : Type} {ids : Audit.Row} {inputs Ω : List Audit.Bits} {m h K M d : Nat}
  {B : Audit.C8.Grid β} {E : Audit.C8.Code (Fin m) β} {v : Fin m → Audit.Spec.Test.Column},
  Audit.C8.Fast m h K M B E d →
    Audit.C8.Ready ids inputs (Audit.C8.finGrid m) v →
      Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
        ∀ (g : Audit.Packing.Signal),
          have ns := Audit.Spec.Test.noise ids (Audit.C8.columns B E v);
          3 * Audit.Spec.mass ns *
              (Audit.Spec.mass Ω ^ 2 - Audit.Spec.energy ids (Audit.Spec.coef Ω g)) ≤
            4 * ↑(M ^ h) *
              (Audit.Spec.mass ns * Audit.Spec.mass Ω ^ 2 +
                2 * Audit.Spec.mass Ω * Audit.Spec.corr Ω ns g)
```

### 0601 · [Audit.C8.repair_cost](../MCSPAudit/CodeGap.lean#L63)

```lean
∀ {β : Type} {ids : Audit.Row} {inputs Ω : List Audit.Bits} {m h K M d : Nat}
  {B : Audit.C8.Grid β} {E : Audit.C8.Code (Fin m) β} {v : Fin m → Audit.Spec.Test.Column}
  {A : List Audit.Bits} {o : Audit.Program.Wire} {p : List Audit.Program.Op} {P : Audit.Row}
  {R b width : Nat},
  Audit.C8.Fast m h K M B E d →
    Audit.C8.Ready ids inputs (Audit.C8.finGrid m) v →
      Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
        Audit.Packing.Sample Ω A o p ids P R b →
          ids ≠ [] →
            Audit.Spec.projects Ω ids width →
              6 ≤ width →
                have τ :=
                  Audit.Packing.slack p.length (List.length ids)
                    (Audit.Packing.lossK p.length (List.length ids) (List.length P) R b);
                ∃ w,
                  (∀ (j : Nat), (w j).src ∈ ids) ∧
                    ↑(Audit.total Ω (Audit.Repair.U o p w)) ≤
                      26 * ↑(M ^ h) * Audit.Spec.mass Ω * ↑τ
```

## CodeInner

[Module](../MCSPAudit/CodeInner.lean) · 7 named theorems

### 0602 · [Audit.C8.Inner.table_ok](../MCSPAudit/CodeInner.lean#L14)

```lean
Audit.C8.Inner.pairs.length = 36 ∧
  Audit.C8.Inner.pairs.Nodup ∧ ∀ (i j : Fin 9), (i, j) ∈ Audit.C8.Inner.pairs ↔ i < j
```

### 0603 · [Audit.C8.Inner.phi_lin](../MCSPAudit/CodeInner.lean#L23)

```lean
∀ (x y : Audit.C8.Inner.Symbol),
  Audit.C8.Inner.phi (Audit.C8.add x y) =
    Audit.C8.add (Audit.C8.Inner.phi x) (Audit.C8.Inner.phi y)
```

### 0604 · [Audit.C8.Inner.phi_zero](../MCSPAudit/CodeInner.lean#L31)

```lean
Audit.C8.Inner.phi Audit.C8.nilV = Audit.C8.nilV
```

### 0605 · [Audit.C8.Inner.encode_inj](../MCSPAudit/CodeInner.lean#L39)

```lean
∀ {β : Type} (x y : Audit.C8.Inner.Outer β),
  Audit.C8.Inner.encode x = Audit.C8.Inner.encode y → x = y
```

### 0606 · [Audit.C8.Inner.binary_space](../MCSPAudit/CodeInner.lean#L47)

```lean
∀ {β : Type} {C : Audit.C8.Inner.Outer β → Prop},
  Audit.C8.Space C → Audit.C8.Space (Audit.C8.Inner.binary C)
```

### 0607 · [Audit.C8.Inner.binary_dim](../MCSPAudit/CodeInner.lean#L54)

```lean
∀ {β : Type} {C : Audit.C8.Inner.Outer β → Prop} {k : Nat},
  Audit.C8.Dim C k → Audit.C8.Dim (Audit.C8.Inner.binary C) k
```

### 0608 · [Audit.C8.Inner.components](../MCSPAudit/CodeInner.lean#L77)

```lean
∀ {β : Type} {μ : Audit.C8.Inner.Twists} (r : Audit.C8.Inner.Change μ)
  {C W : Audit.C8.Inner.Outer β → Prop},
  Audit.C8.Space W →
    (∀ (x y : Audit.C8.Inner.Outer β),
        C x → C y → ∀ (t : Fin 5), W (Audit.C8.Inner.twist (μ t) x y)) →
      ∀ {x : Audit.C8.Vec (β × Fin 45)},
        Audit.C8.Square (Audit.C8.Inner.binary C) x →
          ∀ (t : Fin 5), W (Audit.C8.Inner.unpack r x t)
```

## CodeOuter

[Module](../MCSPAudit/CodeOuter.lean) · 3 named theorems

### 0609 · [Audit.C8.Inner.count_blocks](../MCSPAudit/CodeOuter.lean#L8)

```lean
∀ {β : Type} {μ : Audit.C8.Inner.Twists} (l : List β) (r : Audit.C8.Inner.Change μ)
  (x : Audit.C8.Vec (β × Fin 45)) (t : Fin 5),
  List.countP (Audit.C8.Inner.nz (Audit.C8.Inner.unpack r x t)) l ≤
    List.countP x
      (List.flatMap (fun i => List.map (fun k => (i, k)) (Audit.C8.finGrid 45).pts) l)
```

### 0610 · [Audit.C8.Inner.binary_distance](../MCSPAudit/CodeOuter.lean#L28)

```lean
∀ {β : Type} {μ : Audit.C8.Inner.Twists} {C W : Audit.C8.Inner.Outer β → Prop}
  (r : Audit.C8.Inner.Change μ) (B : Audit.C8.Grid β) (d : Nat),
  Audit.C8.Space W →
    (∀ (x y : Audit.C8.Inner.Outer β),
        C x → C y → ∀ (t : Fin 5), W (Audit.C8.Inner.twist (μ t) x y)) →
      (∀ (x : Audit.C8.Inner.Outer β),
          W x → x ≠ Audit.C8.nilV → d ≤ List.countP (Audit.C8.Inner.nz x) B.pts) →
        Audit.C8.Apart (Audit.C8.cross B (Audit.C8.finGrid 45)).pts (Audit.C8.Inner.binary C)
          d
```

### 0611 · [Audit.C8.Inner.concatenate](../MCSPAudit/CodeOuter.lean#L56)

```lean
∀ {μ : Audit.C8.Inner.Twists} {P g : Nat → Nat} (r : Audit.C8.Inner.Change μ),
  Audit.C8.Inner.Evaluations P g μ → Audit.C8.Proposition15 P g
```

## CodePad

[Module](../MCSPAudit/CodePad.lean) · 5 named theorems

### 0612 · [Audit.C8.fits_grid](../MCSPAudit/CodePad.lean#L10)

```lean
∀ {α : Type} {m : Nat} (A : Audit.C8.Grid α),
  m ≤ A.pts.length → Nonempty (Audit.C8.Embed (Fin m) α)
```

### 0613 · [Audit.C8.read_back](../MCSPAudit/CodePad.lean#L44)

```lean
∀ {α γ : Type} (e : Audit.C8.Embed γ α) (x : Audit.C8.Vec γ) (i : γ),
  Audit.C8.extend e x (e.f i) = x i
```

### 0614 · [Audit.C8.pad_cost](../MCSPAudit/CodePad.lean#L60)

```lean
∀ {α β γ : Type} {E : Audit.C8.Code α β} {n : Nat} (e : Audit.C8.Embed γ α),
  Audit.C8.Cost E n → Audit.C8.Cost (Audit.C8.pad e E) n
```

### 0615 · [Audit.C8.pad_dist](../MCSPAudit/CodePad.lean#L72)

```lean
∀ {α β γ : Type} {E : Audit.C8.Code α β} {l : List β} {D : Nat} (e : Audit.C8.Embed γ α),
  Audit.C8.Apart l (Audit.C8.image E) D →
    Audit.C8.Apart l (Audit.C8.image (Audit.C8.pad e E)) D
```

### 0616 · [Audit.C8.cost_up](../MCSPAudit/CodePad.lean#L78)

```lean
∀ {α β : Type} {E : Audit.C8.Code α β} {n m : Nat},
  Audit.C8.Cost E n → n ≤ m → Audit.C8.Cost E m
```

## CodePair

[Module](../MCSPAudit/CodePair.lean) · 3 named theorems

### 0617 · [Audit.C8.two_encoders](../MCSPAudit/CodePair.lean#L6)

```lean
∀ {α β : Type} {E : Audit.C8.Code α β} {s : Nat},
  Audit.C8.Cost E s →
    ∀ {P : Audit.C8.Pool},
      P Audit.X7.blank →
        ∀ (x y : α → Audit.Packing.Signal),
          Audit.C8.Holds P x →
            Audit.C8.Holds P y →
              ∃ W,
                Audit.C8.Run P W (2 * s) ∧
                  Audit.C8.Holds W (Audit.C8.batchOut E x) ∧
                    Audit.C8.Holds W (Audit.C8.batchOut E y)
```

### 0618 · [Audit.C8.pair_circuit](../MCSPAudit/CodePair.lean#L14)

```lean
∀ {α β : Type} {E : Audit.C8.Code α β} {s : Nat},
  Audit.C8.Cost E s →
    ∀ (B : Audit.C8.Grid β) (ids : Audit.Row) (x y : α → Audit.Packing.Signal),
      Audit.C8.Holds (Audit.X7.Base ids) x →
        Audit.C8.Holds (Audit.X7.Base ids) y →
          Audit.X7.Circuit ids (2 * s)
            (List.map (Audit.C8.batchOut E x) B.pts ++ List.map (Audit.C8.batchOut E y) B.pts)
```

### 0619 · [Audit.C8.rational_budget](../MCSPAudit/CodePair.lean#L27)

```lean
∀ {s p q h m C : Nat},
  s ^ h ≤ C ^ h * m ^ (h + 1) →
    1 ≤ m → 1 ≤ h → q ≤ h * p → (2 * s) ^ q ≤ (2 * C) ^ q * m ^ (q + p)
```

## CodePlaces

[Module](../MCSPAudit/CodePlaces.lean) · 4 named theorems

### 0620 · [Audit.C8.fits](../MCSPAudit/CodePlaces.lean#L10)

```lean
∀ {α : Type} [DecidableEq α] {l r : List α}, l.Nodup → l ⊆ r → l.length ≤ r.length
```

### 0621 · [Audit.C8.step_bound](../MCSPAudit/CodePlaces.lean#L25)

```lean
∀ {P : Nat → Nat} {d₀ : Nat}, Audit.C8.Restriction P d₀ → ∀ (i : Nat), P (i + 1) ≤ d₀ * P i
```

### 0622 · [Audit.C8.tower_tail](../MCSPAudit/CodePlaces.lean#L43)

```lean
∀ {P g : Nat → Nat} {d₀ : Nat},
  Audit.C8.Asymptotic P g d₀ →
    ∃ k, Audit.C8.Tower (fun i => P (k + i)) (fun i => g (k + i)) d₀
```

### 0623 · [Audit.C8.tail_filter](../MCSPAudit/CodePlaces.lean#L61)

```lean
∀ {P g : Nat → Nat} {b : Audit.C8.Inner.Product9},
  Audit.C8.Inner.FilteredTower P g b →
    ∀ (k : Nat), Audit.C8.Inner.FilteredTower (fun i => P (k + i)) (fun i => g (k + i)) b
```

## CodePower

[Module](../MCSPAudit/CodePower.lean) · 3 named theorems

### 0624 · [Audit.C8.tensor_power](../MCSPAudit/CodePower.lean#L5)

```lean
∀ {α β : Type} (E : Audit.C8.Code α β) (A : Audit.C8.Grid α) (B : Audit.C8.Grid β) {d : Nat},
  Audit.C8.Apart B.pts (Audit.C8.image E) d →
    A.pts.length ≤ B.pts.length →
      ∀ (h : Nat),
        1 ≤ h →
          ∃ γ δ C T G,
            C.pts.length = A.pts.length ^ h ∧
              T.pts.length = B.pts.length ^ h ∧
                Audit.C8.Apart T.pts (Audit.C8.image G) (d ^ h) ∧
                  Audit.C8.Cost G (h * A.pts.length * B.pts.length ^ h)
```

### 0625 · [Audit.C8.array](../MCSPAudit/CodePower.lean#L32)

```lean
∀ {β : Type} {n m d h : Nat} (E : Audit.C8.Code (Fin n) β) (B : Audit.C8.Grid β),
  Audit.C8.Apart B.pts (Audit.C8.image E) d →
    n ≤ B.pts.length →
      1 ≤ h →
        m ≤ n ^ h →
          ∃ δ T G,
            T.pts.length = B.pts.length ^ h ∧
              Audit.C8.Apart T.pts (Audit.C8.image G) (d ^ h) ∧
                Audit.C8.Cost G (h * n * B.pts.length ^ h)
```

### 0626 · [Audit.C8.rounding](../MCSPAudit/CodePower.lean#L44)

```lean
∀ (m h : Nat), 1 ≤ m → 1 ≤ h → ∃ n, 1 ≤ n ∧ m ≤ n ^ h ∧ (n - 1) ^ h < m ∧ n ^ h ≤ 2 ^ h * m
```

## CodeSpan

[Module](../MCSPAudit/CodeSpan.lean) · 5 named theorems

### 0627 · [Audit.C8.multiply](../MCSPAudit/CodeSpan.lean#L13)

```lean
∀ {ids : Audit.Row} {js : List Audit.Spec.Test.Column} {x : Audit.Bits},
  Audit.C8.Span ids js x → ∀ (a : Bool), Audit.C8.Span ids js (Audit.Spec.Test.times a x)
```

### 0628 · [Audit.C8.noise_span](../MCSPAudit/CodeSpan.lean#L19)

```lean
∀ {ids : Audit.Row} {js : List Audit.Spec.Test.Column} {j : Audit.Spec.Test.Column},
  j ∈ js → ∀ (p : Audit.Spec.Test.Draw), Audit.C8.Span ids js (Audit.Spec.Test.mask ids j p)
```

### 0629 · [Audit.C8.built_dot](../MCSPAudit/CodeSpan.lean#L36)

```lean
∀ {α : Type} {ids : Audit.Row} {inputs : List Audit.Bits} {js : List Audit.Spec.Test.Column}
  (a : Audit.C8.Vec α) (xs : α → Audit.Bits) (l : List α),
  (∀ (i : α), Audit.Spec.Test.Built ids js inputs (xs i)) →
    Audit.Spec.Test.Built ids js inputs fun j => Audit.C8.dot l a fun i => xs i j
```

### 0630 · [Audit.C8.built_encoded](../MCSPAudit/CodeSpan.lean#L50)

```lean
∀ {α β : Type} {ids : Audit.Row} {inputs : List Audit.Bits} {js : List Audit.Spec.Test.Column}
  (A : Audit.C8.Grid α) (E : Audit.C8.Code α β) (xs : α → Audit.Bits) (b : β),
  (∀ (i : α),
      Audit.Spec.Test.Built ids js inputs fun j => Audit.Spec.Test.one ids j && xs i j) →
    Audit.Spec.Test.Built ids js inputs fun j =>
      Audit.Spec.Test.one ids j && E.enc (fun i => xs i j) b
```

### 0631 · [Audit.C8.span_built](../MCSPAudit/CodeSpan.lean#L69)

```lean
∀ {α β : Type} {ids : Audit.Row} {inputs : List Audit.Bits} {A : Audit.C8.Grid α}
  {v : α → Audit.Spec.Test.Column},
  Audit.C8.Ready ids inputs A v →
    ∀ (B : Audit.C8.Grid β) (E : Audit.C8.Code α β) {x : Audit.Bits},
      Audit.C8.Span ids (Audit.C8.columns B E v) x →
        Audit.Spec.Test.Built ids (Audit.C8.columns B E v) inputs x
```

## CodeTensor

[Module](../MCSPAudit/CodeTensor.lean) · 5 named theorems

### 0632 · [Audit.C8.factor](../MCSPAudit/CodeTensor.lean#L11)

```lean
∀ {α β : Type} (E : Audit.C8.Code α β) (A : Audit.C8.Grid α) (x : Audit.C8.Vec α) (b : β),
  E.enc x b = Audit.C8.dot A.pts (fun i => E.enc (Audit.C8.unitV i) b) x
```

### 0633 · [Audit.C8.pass_dot](../MCSPAudit/CodeTensor.lean#L36)

```lean
∀ {α γ δ : Type} (E : Audit.C8.Code γ δ) (d : δ) (l : List α) (a : Audit.C8.Vec α)
  (x : α → Audit.C8.Vec γ),
  E.enc (fun j => Audit.C8.dot l a fun i => x i j) d = Audit.C8.dot l a fun i => E.enc (x i) d
```

### 0634 · [Audit.C8.commute](../MCSPAudit/CodeTensor.lean#L68)

```lean
∀ {α β γ δ : Type} (A : Audit.C8.Grid α) (E : Audit.C8.Code α β) (F : Audit.C8.Code γ δ)
  (x : Audit.C8.Vec (α × γ)) (b : β) (d : δ),
  (Audit.C8.tensor E F).enc x (b, d) = E.enc (fun i => F.enc (fun j => x (i, j)) d) b
```

### 0635 · [Audit.C8.restrict_square](../MCSPAudit/CodeTensor.lean#L76)

```lean
∀ {β δ : Type} {C : Audit.C8.Vec β → Prop} {S : Audit.C8.Vec δ → Prop} (φ : δ → β),
  (∀ (x : Audit.C8.Vec β), C x → S fun i => x (φ i)) →
    ∀ {x : Audit.C8.Vec β}, Audit.C8.Square C x → Audit.C8.Square S fun i => x (φ i)
```

### 0636 · [Audit.C8.tensor_distance](../MCSPAudit/CodeTensor.lean#L84)

```lean
∀ {α β γ δ : Type} (A : Audit.C8.Grid α) (B : Audit.C8.Grid β) (T : Audit.C8.Grid δ)
  {E : Audit.C8.Code α β} {F : Audit.C8.Code γ δ} {d e : Nat},
  Audit.C8.Apart B.pts (Audit.C8.image E) d →
    Audit.C8.Apart T.pts (Audit.C8.image F) e →
      Audit.C8.Apart (Audit.C8.cross B T).pts (Audit.C8.image (Audit.C8.tensor E F)) (d * e)
```

## CodeTower

[Module](../MCSPAudit/CodeTower.lean) · 4 named theorems

### 0637 · [Audit.C8.field_constants](../MCSPAudit/CodeTower.lean#L26)

```lean
101 * 23 < 5 * 465 ∧ 17 * 23 < 465 ∧ 2 * 15 * 31 = 2 * 465 ∧ 15 + 31 = 2 * 23
```

### 0638 · [Audit.C8.estimates](../MCSPAudit/CodeTower.lean#L29)

```lean
∀ (p g n : Nat),
  101 ≤ p →
    101 * g ≤ 5 * p →
      20 * n ≤ p - 1 →
        have a := (p - 1) / 18;
        have d := p - 1 - 17 * a;
        g ≤ a ∧
          17 * a < p - 1 ∧
            n ≤ 9 * (a + 1 - g) ∧
              n ≤ 45 * (p - 1) ∧ 0 < d ∧ d ≤ 45 * (p - 1) ∧ 45 * (p - 1) ≤ 810 * d
```

### 0639 · [Audit.C8.first_level](../MCSPAudit/CodeTower.lean#L38)

```lean
∀ {P g : Nat → Nat} {d₀ : Nat},
  Audit.C8.Tower P g d₀ →
    ∀ (n : Nat), 1 ≤ n → ∃ i, 20 * n ≤ P i - 1 ∧ P i - 1 ≤ (P 0 + 20 * d₀) * n
```

### 0640 · [Audit.C8.base_family](../MCSPAudit/CodeTower.lean#L54)

```lean
∀ {P g : Nat → Nat} {d₀ : Nat},
  Audit.C8.Tower P g d₀ →
    Audit.C8.Proposition15 P g → Audit.C8.LinearLength (45 * (P 0 + 20 * d₀)) 810
```

## Systematic

[Module](../MCSPAudit/Systematic.lean) · 2 named theorems

### 0641 · [Audit.C8.pivot](../MCSPAudit/Systematic.lean#L11)

```lean
∀ {β : Type} {C : Audit.C8.Vec β → Prop},
  Audit.C8.Space C →
    ∀ {n : Nat},
      Audit.C8.Dim C (n + 1) →
        ∃ p v,
          C v ∧
            v p = true ∧
              Audit.C8.Space (Audit.C8.fixed C p) ∧ Audit.C8.Dim (Audit.C8.fixed C p) n
```

### 0642 · [Audit.C8.systematic](../MCSPAudit/Systematic.lean#L55)

```lean
∀ {β : Type} {n : Nat} {C : Audit.C8.Vec β → Prop},
  Audit.C8.Space C → Audit.C8.Dim C n → ∃ E, ∀ (x : Audit.C8.Vec (Fin n)), C (E.enc x)
```
