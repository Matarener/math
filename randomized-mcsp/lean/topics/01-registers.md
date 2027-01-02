# 01 · Register programs and physical gates

[Catalogue](README.md) · [Guide](../README.md) · [Start in Register](../MCSPAudit/Register.lean)

18 modules · 181 theorems · Draft 5-6

Map each charge to a physical instruction, even when later writes reuse a register.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[ChainRoute](#chainroute) · [Chop](#chop) · [Coverage](#coverage) · [Cut](#cut) · [Forest](#forest) · [Guards](#guards) · [Hits](#hits) · [Integration](#integration) · [Linearize](#linearize) · [Lowering](#lowering) · [Mark](#mark) · [Normalize](#normalize) · [Physical](#physical) · [Register](#register) · [Routing](#routing) · [Select](#select) · [Static](#static) · [Trees](#trees)

## ChainRoute

[Module](../MCSPAudit/ChainRoute.lean) · 14 named theorems

### 0001 · [Audit.Cut.read_frames](../MCSPAudit/ChainRoute.lean#L9)

```lean
∀ (h : Audit.Guards.Tests) (x : Option Audit.Bits),
  Audit.Guards.before x (Audit.Cut.frames h) = h
```

### 0002 · [Audit.Cut.empty_cover](../MCSPAudit/ChainRoute.lean#L19)

```lean
∀ (x : Audit.Bits) (fs : Audit.Guards.Slots), Audit.Cut.Cover x [] fs
```

### 0003 · [Audit.Cut.fit_append](../MCSPAudit/ChainRoute.lean#L25)

```lean
∀ {x : Audit.Bits} {a b : List Audit.Guards.Tests} {f g : Audit.Guards.Slots},
  Audit.Guards.Fits x a f → Audit.Guards.Fits x b g → Audit.Guards.Fits x (a ++ b) (f ++ g)
```

### 0004 · [Audit.Cut.Cover.join](../MCSPAudit/ChainRoute.lean#L32)

```lean
∀ {x : Audit.Bits} {a b : List Audit.Guards.Tests} {f g : Audit.Guards.Slots},
  Audit.Cut.Cover x a f → Audit.Cut.Cover x b g → Audit.Cut.Cover x (a ++ b) (f ++ g)
```

### 0005 · [Audit.Cut.Cover.permute](../MCSPAudit/ChainRoute.lean#L38)

```lean
∀ {x : Audit.Bits} {a : List Audit.Guards.Tests} {f g : Audit.Guards.Slots},
  Audit.Cut.Cover x a f → List.Perm f g → Audit.Cut.Cover x a g
```

### 0006 · [Audit.Cut.Cover.pad](../MCSPAudit/ChainRoute.lean#L43)

```lean
∀ {x : Audit.Bits} {a : List Audit.Guards.Tests} {f : Audit.Guards.Slots},
  Audit.Cut.Cover x a f → ∀ (g : Audit.Guards.Slots), Audit.Cut.Cover x a (f ++ g)
```

### 0007 · [Audit.Cut.visit_more](../MCSPAudit/ChainRoute.lean#L53)

```lean
∀ (x : Audit.Bits) (p : Audit.Path) (s : Audit.Side) (k b : Bool),
  Audit.Guards.visited x (p ++ [Audit.Cut.nextStep k s b]) =
    if Audit.Guards.pass (Audit.Guards.visited x p) x = true then
      Audit.Cut.down k s (Audit.Guards.visited x p)
    else Audit.Guards.visited x p
```

### 0008 · [Audit.Cut.start](../MCSPAudit/ChainRoute.lean#L73)

```lean
∀ (x : Audit.Bits) (h : Audit.Guards.Tests), Audit.Cut.Pending x [] h []
```

### 0009 · [Audit.Cut.forward](../MCSPAudit/ChainRoute.lean#L76)

```lean
∀ {x : Audit.Bits} {p : Audit.Path} {h : Audit.Guards.Tests} {ps : Audit.Guards.Slots},
  Audit.Cut.Pending x p h ps →
    ∀ (k : Bool) (s : Audit.Side) (b : Bool),
      Audit.Cut.Pending x (p ++ [Audit.Cut.nextStep k s b]) (Audit.Cut.down k s h)
        (ps ++ Audit.Cut.own k h)
```

### 0010 · [Audit.Cut.wrap_more](../MCSPAudit/ChainRoute.lean#L105)

```lean
∀ (p : Audit.Path) (k : Bool) (s : Audit.Side) (b : Bool) (m : Audit.Marked),
  Audit.Cut.wrap p (Audit.Cut.extendM k s b m) =
    Audit.Cut.wrap (p ++ [Audit.Cut.nextStep k s b]) m
```

### 0011 · [Audit.Cut.wrap_pin](../MCSPAudit/ChainRoute.lean#L109)

```lean
∀ (p : Audit.Path) (b : Bool), Audit.Cut.wrap p (Audit.Marked.pin [] b) = Audit.Marked.pin p b
```

### 0012 · [Audit.Cut.wrap_hit](../MCSPAudit/ChainRoute.lean#L111)

```lean
∀ (p : Audit.Path) (l r : Audit.Side),
  Audit.Cut.wrap p (Audit.Marked.hit [] l r) = Audit.Marked.hit p l r
```

### 0013 · [Audit.Cut.wrap_fork](../MCSPAudit/ChainRoute.lean#L113)

```lean
∀ (p : Audit.Path) (k : Bool) (op : Bool → Bool → Bool) (l r : Audit.Marked),
  Audit.Cut.wrap p (Audit.Marked.fork [] k op l r) = Audit.Marked.fork p k op l r
```

### 0014 · [Audit.Cut.supports_flip](../MCSPAudit/ChainRoute.lean#L122)

```lean
∀ (x : Audit.Bits) (h : Audit.Guards.Tests) (fs : Audit.Guards.Slots) (v : Audit.Cut.View)
  (b : Bool),
  Audit.Cut.Supports x h fs v → Audit.Cut.Supports x h fs (Audit.Cut.View.flip b v)
```

## Chop

[Module](../MCSPAudit/Chop.lean) · 7 named theorems

### 0015 · [Audit.Cut.bounded_app](../MCSPAudit/Chop.lean#L25)

```lean
∀ (B : Nat) (a b : Audit.Cut.Grove),
  Audit.Cut.Bounded B (a ++ b) ↔ Audit.Cut.Bounded B a ∧ Audit.Cut.Bounded B b
```

### 0016 · [Audit.Cut.sat_app](../MCSPAudit/Chop.lean#L29)

```lean
∀ (x y s : Audit.Bits) (a b : Audit.Cut.Grove),
  Audit.Cut.Sat x y s (a ++ b) ↔ Audit.Cut.Sat x y s a ∧ Audit.Cut.Sat x y s b
```

### 0017 · [Audit.Cut.inv_app](../MCSPAudit/Chop.lean#L33)

```lean
∀ (a b : Audit.Cut.Grove),
  Audit.Cut.inventory (a ++ b) = Audit.Cut.inventory a ++ Audit.Cut.inventory b
```

### 0018 · [Audit.Cut.safe_detach](../MCSPAudit/Chop.lean#L44)

```lean
∀ {B : Nat},
  0 < B →
    ∀ {t : Audit.Cut.Raw} {c : Audit.Cut.Chunk},
      Audit.Cut.Safe B t c →
        Audit.Cut.Safe B t (Audit.Cut.detach B c) ∧
          (Audit.Cut.detach B c).root.tags.length < B
```

### 0019 · [Audit.Cut.join_safe](../MCSPAudit/Chop.lean#L68)

```lean
∀ {B : Nat} {l r : Audit.Cut.Raw} {a b : Audit.Cut.Chunk} (i : Nat) (g : Audit.Program.Op),
  Audit.Cut.Safe B l a ∧ a.root.tags.length < B →
    Audit.Cut.Safe B r b ∧ b.root.tags.length < B →
      Audit.Cut.Safe B (Audit.Cut.Raw.node i g l r)
        { root := Audit.Cut.Raw.node i g a.root b.root, more := a.more ++ b.more }
```

### 0020 · [Audit.Cut.chop_safe](../MCSPAudit/Chop.lean#L89)

```lean
∀ {B : Nat}, 0 < B → ∀ (t : Audit.Cut.Raw), Audit.Cut.Safe B t (Audit.Cut.chop B t)
```

### 0021 · [Audit.Cut.split_spec](../MCSPAudit/Chop.lean#L107)

```lean
∀ {B : Nat},
  0 < B → ∀ (ts : Audit.Cut.Grove), Audit.Cut.SplitSpec B ts (Audit.Cut.splitAll B ts)
```

## Coverage

[Module](../MCSPAudit/Coverage.lean) · 8 named theorems

### 0022 · [Audit.Cut.leaves](../MCSPAudit/Coverage.lean#L15)

```lean
∀ (t : Audit.Cut.Raw), (Audit.Cut.coords t).length ≤ t.tags.length + 1
```

### 0023 · [Audit.Cut.eq_cat](../MCSPAudit/Coverage.lean#L23)

```lean
∀ (x y : Audit.Bits) (is js : List Nat),
  Audit.Cut.EqOn x y (is ++ js) ↔ Audit.Cut.EqOn x y is ∧ Audit.Cut.EqOn x y js
```

### 0024 · [Audit.Cut.raw_local](../MCSPAudit/Coverage.lean#L27)

```lean
∀ (z x y : Audit.Bits) (t : Audit.Cut.Raw),
  Audit.Cut.EqOn x y (Audit.Cut.coords t) →
    Audit.Cut.Raw.eval z x x t = Audit.Cut.Raw.eval z y y t
```

### 0025 · [Audit.Cut.side_local](../MCSPAudit/Coverage.lean#L41)

```lean
∀ (x y : Audit.Bits) (t : Audit.Cut.Raw) (s : Bool),
  Audit.Cut.EqOn x y (Audit.Cut.coords t) →
    (Audit.Cut.signed (Audit.Cut.fixedSide t) s).eval x =
      (Audit.Cut.signed (Audit.Cut.fixedSide t) s).eval y
```

### 0026 · [Audit.Cut.more_same](../MCSPAudit/Coverage.lean#L56)

```lean
∀ {x y : Audit.Bits} {h : Audit.Guards.Tests} (k : Bool) (s : Audit.Side),
  s.eval x = s.eval y → Audit.Cut.same x y h → Audit.Cut.same x y (Audit.Cut.down k s h)
```

### 0027 · [Audit.Cut.local_slots](../MCSPAudit/Coverage.lean#L65)

```lean
∀ (x y : Audit.Bits) (t : Audit.Cut.Raw) (h : Audit.Guards.Tests),
  Audit.Cut.EqOn x y (Audit.Cut.coords t) →
    Audit.Cut.same x y h →
      ∀ (z : List Audit.Guards.Frame),
        z ∈ Audit.Cut.slots t h → Audit.Cut.same x y (Audit.Guards.before none z)
```

### 0028 · [Audit.Cut.rich_pool](../MCSPAudit/Coverage.lean#L85)

```lean
∀ (Ω : List Audit.Bits) (ts : Audit.Cut.Grove) (B : Nat),
  Audit.Cut.Bounded B ts →
    Audit.Cut.Realizes Ω ts B →
      ∀ (z : List Audit.Guards.Frame),
        z ∈ Audit.Cut.pool ts → Audit.Guards.Rich Ω (Audit.Guards.before none z)
```

### 0029 · [Audit.Cut.tail_bound](../MCSPAudit/Coverage.lean#L99)

```lean
∀ (Ω : List Audit.Bits) (o : Audit.Program.Wire) (p : List Audit.Program.Op)
  (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    Audit.Guards.Uniform Ω →
      Audit.Cut.Realizes Ω (Audit.Cut.prepared o p adv B) B →
        (16 *
            Audit.total Ω fun x =>
              Audit.Forest.extra (Audit.Cut.reduced o p adv B x) Audit.Guards.topDown x) ≤
          Ω.length * Audit.Program.ands p
```

## Cut

[Module](../MCSPAudit/Cut.lean) · 13 named theorems

### 0030 · [Audit.Cut.Link.self](../MCSPAudit/Cut.lean#L21)

```lean
∀ (b : Audit.Cut.Link) (x : Audit.Bits), b.val x x = b.truth x
```

### 0031 · [Audit.Cut.Raw.eval_fill](../MCSPAudit/Cut.lean#L52)

```lean
∀ (x y s : Audit.Bits) (j : Nat) (v t : Audit.Cut.Raw),
  Audit.Cut.Raw.eval x y s (Audit.Cut.Raw.fill j v t) =
    Audit.Cut.Raw.eval x y (Audit.Program.write s j (Audit.Cut.Raw.eval x y s v)) t
```

### 0032 · [Audit.Cut.Raw.count_fill](../MCSPAudit/Cut.lean#L59)

```lean
∀ (j : Nat) (v t : Audit.Cut.Raw) (a : Audit.Cut.Tag),
  List.count a (Audit.Cut.Raw.fill j v t).tags =
    List.count a t.tags + Audit.Cut.Raw.refs j t * List.count a v.tags
```

### 0033 · [Audit.Cut.plug_sat](../MCSPAudit/Cut.lean#L78)

```lean
∀ (x y s : Audit.Bits) (j : Nat) (v : Audit.Cut.Raw) (ts : Audit.Cut.Grove),
  Audit.Cut.Sat x y s (Audit.Cut.plug j v ts) ↔
    Audit.Cut.Sat x y (Audit.Program.write s j (Audit.Cut.Raw.eval x y s v)) ts
```

### 0034 · [Audit.Cut.plug_count](../MCSPAudit/Cut.lean#L88)

```lean
∀ (j : Nat) (v : Audit.Cut.Raw) (ts : Audit.Cut.Grove) (a : Audit.Cut.Tag),
  List.count a (Audit.Cut.inventory (Audit.Cut.plug j v ts)) =
    List.count a (Audit.Cut.inventory ts) + Audit.Cut.uses j ts * List.count a v.tags
```

### 0035 · [Audit.Cut.insert_perm](../MCSPAudit/Cut.lean#L104)

```lean
∀ (i : Nat) (g : Audit.Program.Op) (b : Audit.Cut.Link) (ts : Audit.Cut.Grove),
  (Audit.Cut.inventory (Audit.Cut.insert i g b ts)).Perm
    (Audit.Cut.tag i g :: Audit.Cut.inventory ts)
```

### 0036 · [Audit.Cut.insert_sound](../MCSPAudit/Cut.lean#L116)

```lean
∀ (x y s : Audit.Bits) (i : Nat) (g : Audit.Program.Op) (b : Audit.Cut.Link)
  (ts : Audit.Cut.Grove),
  Audit.Cut.Sat x y s (Audit.Cut.insert i g b ts) →
    Audit.Cut.Sat x y (Audit.Program.step g s) ts
```

### 0037 · [Audit.Cut.insert_self](../MCSPAudit/Cut.lean#L129)

```lean
∀ (x s : Audit.Bits) (i : Nat) (g : Audit.Program.Op) (b : Audit.Cut.Link)
  (ts : Audit.Cut.Grove),
  b.truth x = Audit.Cut.Raw.eval x x s (Audit.Cut.single i g) →
    Audit.Cut.Sat x x (Audit.Program.step g s) ts →
      Audit.Cut.Sat x x s (Audit.Cut.insert i g b ts)
```

### 0038 · [Audit.Cut.partition](../MCSPAudit/Cut.lean#L155)

```lean
∀ (o : Audit.Program.Wire) (adv : Audit.Cut.Advice) (p : List Audit.Program.Op) (i : Nat)
  (s : Audit.Cut.Env),
  (Audit.Cut.inventory (Audit.Cut.build o adv p i s)).Perm (Audit.Cut.source p i)
```

### 0039 · [Audit.Cut.anchor](../MCSPAudit/Cut.lean#L163)

```lean
∀ (o : Audit.Program.Wire) (adv : Audit.Cut.Advice) (p : List Audit.Program.Op) (i : Nat)
  (s : Audit.Cut.Env) (x : Audit.Bits), Audit.Cut.Sat x x (s x) (Audit.Cut.build o adv p i s)
```

### 0040 · [Audit.Cut.sound](../MCSPAudit/Cut.lean#L171)

```lean
∀ (o : Audit.Program.Wire) (adv : Audit.Cut.Advice) (p : List Audit.Program.Op) (i : Nat)
  (s : Audit.Cut.Env) (x y : Audit.Bits),
  Audit.Cut.Sat x y (s y) (Audit.Cut.build o adv p i s) →
    Audit.Program.run o p (s y) = Audit.Program.run o p (s x)
```

### 0041 · [Audit.Cut.numbers](../MCSPAudit/Cut.lean#L182)

```lean
∀ (p : List Audit.Program.Op) (i : Nat),
  List.map Prod.fst (Audit.Cut.source p i) = List.range' i p.length
```

### 0042 · [Audit.Cut.source_cost](../MCSPAudit/Cut.lean#L188)

```lean
∀ (p : List Audit.Program.Op) (i : Nat),
  List.countP (fun a => !a.snd) (Audit.Cut.source p i) = Audit.Program.xors p ∧
    List.countP Prod.snd (Audit.Cut.source p i) = Audit.Program.ands p
```

## Forest

[Module](../MCSPAudit/Forest.lean) · 7 named theorems

### 0043 · [Audit.Part.valid](../MCSPAudit/Forest.lean#L36)

```lean
∀ (R : Audit.Reducer) (x y : Audit.Bits) (p : Audit.Part),
  Audit.Agree x y (Audit.Part.rows R x p) → Audit.Part.holds x y p
```

### 0044 · [Audit.Part.payment](../MCSPAudit/Forest.lean#L50)

```lean
∀ (R : Audit.Reducer) (x : Audit.Bits) (p : Audit.Part),
  Audit.excess (Audit.Part.rows R x p) ≤ p.cost ∧
    List.length (Audit.Part.rows R x p) ≤
      p.comparisons + 13 * p.marks + Audit.Part.extra R x p
```

### 0045 · [Audit.Forest.payment](../MCSPAudit/Forest.lean#L71)

```lean
∀ (f : Audit.Forest) (R : Audit.Reducer) (x : Audit.Bits),
  Audit.excess (f.rows R x) ≤ f.cost ∧
    (f.rows R x).length ≤ f.comparisons + 13 * f.marks + f.extra R x
```

### 0046 · [Audit.Forest.valid](../MCSPAudit/Forest.lean#L82)

```lean
∀ (f : Audit.Forest) (R : Audit.Reducer) (x y : Audit.Bits),
  Audit.Agree x y (R.keep (f.rows R x)) → ∀ (p : Audit.Part), p ∈ f → Audit.Part.holds x y p
```

### 0047 · [Audit.Forest.budget](../MCSPAudit/Forest.lean#L89)

```lean
∀ (f : Audit.Forest) (R : Audit.Reducer) (x : Audit.Bits),
  Audit.load (R.keep (f.rows R x)) ≤ f.cost + 2 * List.length (R.keep (f.rows R x)) ∧
    List.length (R.keep (f.rows R x)) ≤ f.comparisons + 13 * f.marks + f.extra R x
```

### 0048 · [Audit.fiberBound](../MCSPAudit/Forest.lean#L108)

```lean
∀ (A : List Audit.Bits) (ids : List Nat) (acc : Audit.Bits → Prop) (b : Nat),
  Audit.Local A ids acc →
    A.length ≤ 2 ^ b →
      ids.Nodup →
        ∀ (x : Audit.Bits),
          x ∈ A →
            ∀ (rs : Audit.Rows),
              (∀ (y : Audit.Bits), Audit.Agree x y rs → acc y) →
                2 * ids.length ≤ Audit.load rs + List.length rs + 2 * b
```

### 0049 · [Audit.perAnchor](../MCSPAudit/Forest.lean#L130)

```lean
∀ (A : List Audit.Bits) (ids : List Nat) (acc : Audit.Bits → Prop) (b : Nat),
  Audit.Local A ids acc →
    A.length ≤ 2 ^ b →
      ids.Nodup →
        ∀ (x : Audit.Bits),
          x ∈ A →
            ∀ (f : Audit.Forest) (R : Audit.Reducer),
              (∀ (y : Audit.Bits),
                  (∀ (p : Audit.Part), p ∈ f → Audit.Part.holds x y p) → acc y) →
                2 * ids.length ≤
                  f.cost + 2 * b + 3 * (f.comparisons + 13 * f.marks + f.extra R x)
```

## Guards

[Module](../MCSPAudit/Guards.lean) · 13 named theorems

### 0050 · [Audit.Guards.shift_parity](../MCSPAudit/Guards.lean#L12)

```lean
∀ (x y z : Audit.Bits) (r : Audit.Row),
  Audit.parity (Audit.Guards.shift y z x) r =
    (Audit.parity x r ^^ (Audit.parity y r ^^ Audit.parity z r))
```

### 0051 · [Audit.Guards.shift_side](../MCSPAudit/Guards.lean#L22)

```lean
∀ (x y z : Audit.Bits) (s : Audit.Side),
  s.eval (Audit.Guards.shift y z x) = (s.eval x ^^ (s.eval y ^^ s.eval z))
```

### 0052 · [Audit.Guards.split](../MCSPAudit/Guards.lean#L42)

```lean
∀ (Ω : List Audit.Bits) (s : Audit.Side) (t : Audit.Guards.Tests),
  List.countP (Audit.Guards.pass (s :: t)) Ω +
      List.countP (fun x => !s.eval x && Audit.Guards.pass t x) Ω =
    List.countP (Audit.Guards.pass t) Ω
```

### 0053 · [Audit.Guards.half](../MCSPAudit/Guards.lean#L54)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ {s : Audit.Side} {t : Audit.Guards.Tests},
      Audit.Guards.NewRow Ω s t →
        2 * List.countP (Audit.Guards.pass (s :: t)) Ω = List.countP (Audit.Guards.pass t) Ω
```

### 0054 · [Audit.Guards.exact_mass](../MCSPAudit/Guards.lean#L78)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ {t : Audit.Guards.Tests},
      Audit.Guards.Independent Ω t →
        2 ^ List.length t * List.countP (Audit.Guards.pass t) Ω = Ω.length
```

### 0055 · [Audit.Guards.count_le](../MCSPAudit/Guards.lean#L87)

```lean
∀ {α : Type} (xs : List α) (f g : α → Bool),
  (∀ (x : α), x ∈ xs → f x = true → g x = true) → List.countP f xs ≤ List.countP g xs
```

### 0056 · [Audit.Guards.minimum](../MCSPAudit/Guards.lean#L97)

```lean
∀ {P : Nat → Prop}, (∃ n, P n) → ∃ n, P n ∧ ∀ (k : Nat), P k → n ≤ k
```

### 0057 · [Audit.Guards.gate_tail](../MCSPAudit/Guards.lean#L108)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (fixed : Audit.Guards.Tests) (charge : Audit.Bits → Bool) (n : Nat),
      (∀ (x : Audit.Bits),
          x ∈ Ω →
            charge x = true →
              ∃ k,
                Audit.Guards.Ready Ω n (List.take k fixed) ∧
                  Audit.Guards.pass (List.take k fixed) x = true) →
        2 ^ n * List.countP charge Ω ≤ Ω.length
```

### 0058 · [Audit.Guards.Region.accounting](../MCSPAudit/Guards.lean#L150)

```lean
∀ (x : Audit.Bits) (r : Audit.Guards.Region),
  r.old ≤ Audit.Guards.Region.repaired x r ∧
    Audit.Guards.Region.repaired x r ≤ r.old + Audit.Guards.Region.edits x r
```

### 0059 · [Audit.Guards.initial](../MCSPAudit/Guards.lean#L174)

```lean
∀ (x : Audit.Bits) (fs : List Audit.Guards.Frame),
  Audit.Guards.before (some x) fs <+: Audit.Guards.before none fs
```

### 0060 · [Audit.Guards.one_gate](../MCSPAudit/Guards.lean#L195)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (g : Audit.Guards.Gate),
      Audit.Guards.Eligible Ω g → 16 * List.countP g.charged Ω ≤ Ω.length
```

### 0061 · [Audit.Guards.exchange](../MCSPAudit/Guards.lean#L205)

```lean
∀ (Ω : List Audit.Bits) (g : Audit.Guards.Gate) (gs : List Audit.Guards.Gate),
  (List.map (Audit.Guards.charges (g :: gs)) Ω).sum =
    List.countP g.charged Ω + (List.map (Audit.Guards.charges gs) Ω).sum
```

### 0062 · [Audit.Guards.all_gates](../MCSPAudit/Guards.lean#L213)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (gs : List Audit.Guards.Gate),
      (∀ (g : Audit.Guards.Gate), g ∈ gs → Audit.Guards.Eligible Ω g) →
        16 * (List.map (Audit.Guards.charges gs) Ω).sum ≤ Ω.length * gs.length
```

## Hits

[Module](../MCSPAudit/Hits.lean) · 14 named theorems

### 0063 · [Audit.Guards.truth](../MCSPAudit/Hits.lean#L12)

```lean
∀ (z : Audit.Guards.Pair) (x y : Audit.Bits),
  (Audit.Guards.loss z x y).toNat =
    (Audit.Guards.corner z x).toNat * (Audit.Guards.edge z y).toNat +
      (Audit.Guards.edge z x).toNat * (Audit.Guards.corner z y).toNat
```

### 0064 · [Audit.Guards.neg_side](../MCSPAudit/Hits.lean#L18)

```lean
∀ (s : Audit.Side) (x : Audit.Bits), s.neg.eval x = !s.eval x
```

### 0065 · [Audit.Guards.signed_eval](../MCSPAudit/Hits.lean#L23)

```lean
∀ (s : Audit.Side) (a : Bool) (x : Audit.Bits),
  (Audit.Guards.signed s a).eval x = (s.eval x == a)
```

### 0066 · [Audit.Guards.quarter](../MCSPAudit/Hits.lean#L27)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ {z : Audit.Guards.Pair},
      Audit.Guards.Independent Ω [z.fst, z.snd] →
        ∀ (a b : Bool),
          4 * List.countP (fun x => z.fst.eval x == a && z.snd.eval x == b) Ω = Ω.length
```

### 0067 · [Audit.Guards.mass](../MCSPAudit/Hits.lean#L42)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ {z : Audit.Guards.Pair},
      Audit.Guards.Independent Ω [z.fst, z.snd] →
        4 * List.countP (Audit.Guards.corner z) Ω = Ω.length ∧
          2 * List.countP (Audit.Guards.edge z) Ω = Ω.length
```

### 0068 · [Audit.Guards.add_total](../MCSPAudit/Hits.lean#L64)

```lean
∀ (Ω : List Audit.Bits) (a b : Audit.Bits → Nat),
  (Audit.total Ω fun x => a x + b x) = Audit.total Ω a + Audit.total Ω b
```

### 0069 · [Audit.Guards.factor](../MCSPAudit/Hits.lean#L68)

```lean
∀ (Ω : List Audit.Bits) (a : Audit.Bits → Bool) (b : Nat),
  (Audit.total Ω fun x => (a x).toNat * b) = List.countP a Ω * b
```

### 0070 · [Audit.Guards.product](../MCSPAudit/Hits.lean#L76)

```lean
∀ (Ω : List Audit.Bits) (a b : Audit.Bits → Bool),
  (Audit.Guards.pairSum Ω fun x y => (a x).toNat * (b y).toNat) =
    List.countP a Ω * List.countP b Ω
```

### 0071 · [Audit.Guards.add_pairs](../MCSPAudit/Hits.lean#L83)

```lean
∀ (Ω : List Audit.Bits) (a b : Audit.Bits → Audit.Bits → Nat),
  (Audit.Guards.pairSum Ω fun x y => a x y + b x y) =
    Audit.Guards.pairSum Ω a + Audit.Guards.pairSum Ω b
```

### 0072 · [Audit.Guards.one_hit](../MCSPAudit/Hits.lean#L87)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ {z : Audit.Guards.Pair},
      Audit.Guards.Independent Ω [z.fst, z.snd] →
        (4 * Audit.Guards.pairSum Ω fun x y => (Audit.Guards.loss z x y).toNat) =
          Ω.length * Ω.length
```

### 0073 · [Audit.Guards.zero_total](../MCSPAudit/Hits.lean#L100)

```lean
∀ (Ω : List Audit.Bits), (Audit.total Ω fun x => 0) = 0
```

### 0074 · [Audit.Guards.many_hits](../MCSPAudit/Hits.lean#L103)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    ∀ (zs : List Audit.Guards.Pair),
      (∀ (z : Audit.Guards.Pair), z ∈ zs → Audit.Guards.Independent Ω [z.fst, z.snd]) →
        4 * Audit.Guards.pairSum Ω (Audit.Guards.tests zs) = Ω.length * Ω.length * zs.length
```

### 0075 · [Audit.Guards.spoil_total](../MCSPAudit/Hits.lean#L113)

```lean
∀ (Ω : List Audit.Bits) (T L : Audit.Bits → Audit.Bits → Nat) (u : Audit.Bits → Nat),
  (∀ (x : Audit.Bits),
      x ∈ Ω → ∀ (y : Audit.Bits), y ∈ Ω → T x y ≤ L x y + 2 * u x + 2 * u y) →
    Audit.Guards.pairSum Ω T ≤ Audit.Guards.pairSum Ω L + 4 * (Ω.length * Audit.total Ω u)
```

### 0076 · [Audit.Guards.hits_bound](../MCSPAudit/Hits.lean#L139)

```lean
∀ {Ω : List Audit.Bits},
  Audit.Guards.Uniform Ω →
    0 < Ω.length →
      ∀ (zs : List Audit.Guards.Pair),
        (∀ (z : Audit.Guards.Pair), z ∈ zs → Audit.Guards.Independent Ω [z.fst, z.snd]) →
          ∀ (L : Audit.Bits → Audit.Bits → Nat) (u : Audit.Bits → Nat) (τ : Nat),
            2 * Audit.Guards.pairSum Ω L ≤ Ω.length * (Ω.length * τ) →
              (∀ (x : Audit.Bits),
                  x ∈ Ω →
                    ∀ (y : Audit.Bits),
                      y ∈ Ω → Audit.Guards.tests zs x y ≤ L x y + 2 * u x + 2 * u y) →
                Ω.length * zs.length ≤ 2 * (Ω.length * τ) + 16 * Audit.total Ω u
```

## Integration

[Module](../MCSPAudit/Integration.lean) · 6 named theorems

### 0077 · [Audit.Cut.retained_spec](../MCSPAudit/Integration.lean#L9)

```lean
∀ (x : Audit.Bits) (ts : Audit.Cut.Grove),
  Audit.Cut.forest x (Audit.Cut.retained x ts) = Audit.Cut.prune x (Audit.Cut.forest x ts) ∧
    (Audit.Cut.traceIds x (Audit.Cut.retained x ts)).Sublist (Audit.Cut.traceIds x ts)
```

### 0078 · [Audit.Cut.after_erasure](../MCSPAudit/Integration.lean#L25)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      have ts := Audit.Cut.prepared o p adv B;
      have saved := Audit.Cut.traceIds x (Audit.Cut.retained x ts);
      saved.Sublist (Audit.Cut.traceIds x ts) ∧
        (List.map Prod.fst saved).Nodup ∧
          List.map Prod.snd saved = Audit.Cut.layout (Audit.Cut.reduced o p adv B x)
```

### 0079 · [Audit.Cut.fromProgram](../MCSPAudit/Integration.lean#L40)

```lean
∀ (Ω A : List Audit.Bits) (ids : List Nat) (o : Audit.Program.Wire)
  (prog : List Audit.Program.Op) (short : Audit.Bits → Prop) (d : Audit.Bits)
  (adv : Audit.Cut.Advice) (B : Nat) (u : Audit.Bits → Nat) (zs : List Audit.Guards.Pair)
  (L : Audit.Bits → Audit.Bits → Nat) (N p b H originalCount τ G : Nat),
  0 < Ω.length →
    Audit.Guards.Uniform Ω →
      Ω ⊆ A →
        (Audit.Local A ids fun x => Audit.Program.run o prog x = true) →
          A.length ≤ 2 ^ b →
            ids.Nodup →
              N ≤ ids.length + p →
                0 < B →
                  (∀ (x : Audit.Bits), x ∈ Ω → Audit.Program.run o prog x = true) →
                    Audit.Cut.Realizes Ω (Audit.Cut.prepared o prog adv B) B →
                      Audit.RepairData Ω (Audit.Cut.reduced o prog adv B) u H zs.length
                          originalCount →
                        (∀ (z : Audit.Guards.Pair),
                            z ∈ zs → Audit.Guards.Independent Ω [z.fst, z.snd]) →
                          2 * Audit.Guards.pairSum Ω L ≤ Ω.length * (Ω.length * τ) →
                            (∀ (x : Audit.Bits),
                                x ∈ Ω →
                                  ∀ (y : Audit.Bits),
                                    y ∈ Ω →
                                      Audit.Guards.tests zs x y ≤ L x y + 2 * u x + 2 * u y) →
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
                                          (Ω.length *
                                            (Audit.Program.ports o prog d).length)) →
                                  280 * (Ω.length * N) + 7 * G ≤
                                    140 * (Ω.length * prog.length) +
                                        112 *
                                          (2 * (Ω.length * p + Ω.length * b) + 3 * Ω.length +
                                                25 * (Ω.length * H) +
                                              44 * (Ω.length * τ) +
                                            423 * Audit.total Ω u) +
                                      63 * Ω.length
```

### 0080 · [Audit.Cut.Examples.shared_xor](../MCSPAudit/Integration.lean#L76)

```lean
List.map Prod.fst
      (Audit.Cut.inventory
        (Audit.Cut.initial Audit.Cut.Examples.outWire Audit.Cut.Examples.diamond
          Audit.Cut.Examples.noGuess)) =
    [0, 2, 1] ∧
  List.length
        (Audit.Cut.initial Audit.Cut.Examples.outWire Audit.Cut.Examples.diamond
          Audit.Cut.Examples.noGuess) =
      2 ∧
    (Audit.Cut.prepared Audit.Cut.Examples.outWire Audit.Cut.Examples.diamond
          Audit.Cut.Examples.noGuess 1).length =
      3
```

### 0081 · [Audit.Cut.Examples.same_register](../MCSPAudit/Integration.lean#L82)

```lean
List.map Prod.fst
      (Audit.Cut.inventory
        (Audit.Cut.initial Audit.Cut.Examples.outWire Audit.Cut.Examples.overwrite
          Audit.Cut.Examples.noGuess)) =
    [0, 2, 1] ∧
  List.length
      (Audit.Cut.initial Audit.Cut.Examples.outWire Audit.Cut.Examples.overwrite
        Audit.Cut.Examples.noGuess) =
    2
```

### 0082 · [Audit.Cut.Examples.unsafe_inlining](../MCSPAudit/Integration.lean#L87)

```lean
have a := Audit.Cut.single 0 (Audit.Cut.Examples.gate 2 0 1 false);
have b := Audit.Cut.single 1 (Audit.Cut.Examples.gate 4 2 2 true);
List.map Prod.fst (Audit.Cut.Raw.fill 2 a b).tags = [1, 0, 0] ∧
  List.map Prod.fst
      (Audit.Cut.inventory
        (Audit.Cut.initial Audit.Cut.Examples.outWire
          [Audit.Cut.Examples.gate 2 0 1 false, Audit.Cut.Examples.gate 4 2 2 true]
          Audit.Cut.Examples.noGuess)) =
    [0, 1]
```

## Linearize

[Module](../MCSPAudit/Linearize.lean) · 6 named theorems

### 0083 · [Audit.Program.costs](../MCSPAudit/Linearize.lean#L42)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (d : Audit.Bits),
  (Audit.Program.ports o p d).length = 2 * Audit.Program.ands p + 1 ∧
    Audit.Program.xors p + Audit.Program.ands p = p.length
```

### 0084 · [Audit.Program.lin_add](../MCSPAudit/Linearize.lean#L51)

```lean
∀ (g : Audit.Program.Op) (x y : Audit.Bits),
  Audit.Program.lin g (Audit.Program.add x y) =
    Audit.Program.add (Audit.Program.lin g x) (Audit.Program.lin g y)
```

### 0085 · [Audit.Program.linear](../MCSPAudit/Linearize.lean#L60)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (x y : Audit.Bits),
  Audit.Program.ports o p (Audit.Program.add x y) =
    List.zipWith (fun x1 x2 => x1 ^^ x2) (Audit.Program.ports o p x)
      (Audit.Program.ports o p y)
```

### 0086 · [Audit.Program.step_diff](../MCSPAudit/Linearize.lean#L67)

```lean
∀ (g : Audit.Program.Op) (x d : Audit.Bits),
  (g.isAnd = true → d g.left.src = false ∧ d g.right.src = false) →
    Audit.Program.step g (Audit.Program.add x d) =
      Audit.Program.add (Audit.Program.step g x) (Audit.Program.lin g d)
```

### 0087 · [Audit.Program.period](../MCSPAudit/Linearize.lean#L86)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (d : Audit.Bits),
  Audit.Program.Kernel o p d →
    ∀ (x : Audit.Bits),
      Audit.Program.run o p (Audit.Program.add x d) = Audit.Program.run o p x
```

### 0088 · [Audit.Program.distance](../MCSPAudit/Linearize.lean#L104)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (short : Audit.Bits → Prop),
  (∀ (d : Audit.Bits),
      short d →
        ∃ x, Audit.Program.run o p (Audit.Program.add x d) ≠ Audit.Program.run o p x) →
    ∀ (d : Audit.Bits), short d → ¬Audit.Program.Kernel o p d
```

## Lowering

[Module](../MCSPAudit/Lowering.lean) · 10 named theorems

### 0089 · [Audit.Cut.leaf_spec](../MCSPAudit/Lowering.lean#L13)

```lean
∀ (b : Audit.Cut.Link) (x y : Audit.Bits),
  Audit.Cut.View.eval y (b.leaf x) = b.val x y ∧ (b.leaf x).slots = []
```

### 0090 · [Audit.Cut.target_len](../MCSPAudit/Lowering.lean#L30)

```lean
∀ (b : Audit.Cut.Link) (x : Audit.Bits), List.length (b.target x) ≤ 1
```

### 0091 · [Audit.Cut.target_diff](../MCSPAudit/Lowering.lean#L34)

```lean
∀ (b : Audit.Cut.Link) (x y : Audit.Bits),
  (b.val x x ^^ b.val x y) = (Audit.parity x (b.target x) ^^ Audit.parity y (b.target x))
```

### 0092 · [Audit.Cut.order_perm](../MCSPAudit/Lowering.lean#L58)

```lean
∀ {α : Type} (k : Bool) (a b : List α), (Audit.Cut.order k a b).Perm (a ++ b)
```

### 0093 · [Audit.Cut.map_order](../MCSPAudit/Lowering.lean#L64)

```lean
∀ (k : Bool) (a b : List Audit.Cut.Tag),
  List.map Prod.snd (Audit.Cut.order k a b) =
    Audit.Cut.order k (List.map Prod.snd a) (List.map Prod.snd b)
```

### 0094 · [Audit.Cut.faithful](../MCSPAudit/Lowering.lean#L68)

```lean
∀ (x : Audit.Bits) (t : Audit.Cut.Raw),
  (Audit.Cut.lower x t).ids.Perm t.tags ∧
    List.map Prod.snd (Audit.Cut.lower x t).ids = (Audit.Cut.lower x t).v.slots ∧
      ∀ (y : Audit.Bits),
        Audit.Cut.View.eval y (Audit.Cut.lower x t).v = Audit.Cut.Raw.eval x y y t
```

### 0095 · [Audit.Cut.finish_slots](../MCSPAudit/Lowering.lean#L92)

```lean
∀ (x : Audit.Bits) (b : Audit.Cut.Link) (v : Audit.Cut.View),
  Audit.Cut.partSlots (Audit.Cut.finish x b v) = v.slots
```

### 0096 · [Audit.Cut.finish_sound](../MCSPAudit/Lowering.lean#L95)

```lean
∀ (x y : Audit.Bits) (b : Audit.Cut.Link) (v : Audit.Cut.View),
  Audit.Cut.View.eval x v = b.val x x →
    Audit.Part.holds x y (Audit.Cut.finish x b v) → Audit.Cut.View.eval y v = b.val x y
```

### 0097 · [Audit.Cut.forest_spec](../MCSPAudit/Lowering.lean#L115)

```lean
∀ (x : Audit.Bits) (ts : Audit.Cut.Grove),
  (Audit.Cut.traceIds x ts).Perm (Audit.Cut.inventory ts) ∧
    List.map Prod.snd (Audit.Cut.traceIds x ts) = Audit.Cut.layout (Audit.Cut.forest x ts)
```

### 0098 · [Audit.Cut.glue](../MCSPAudit/Lowering.lean#L127)

```lean
∀ (x y : Audit.Bits) (ts : Audit.Cut.Grove),
  Audit.Cut.Sat x x x ts →
    (∀ (part : Audit.Part), part ∈ Audit.Cut.forest x ts → Audit.Part.holds x y part) →
      Audit.Cut.Sat x y y ts
```

## Mark

[Module](../MCSPAudit/Mark.lean) · 13 named theorems

### 0099 · [Audit.Cut.side_cost](../MCSPAudit/Mark.lean#L28)

```lean
∀ (s : Audit.Side), List.countP (fun x => !x) (Audit.Cut.sideSlots s) = s.cost
```

### 0100 · [Audit.Cut.path_cost](../MCSPAudit/Mark.lean#L31)

```lean
∀ (p : Audit.Path), List.countP (fun x => !x) (Audit.Cut.pathSlots p) = p.cost
```

### 0101 · [Audit.Cut.mark_cost](../MCSPAudit/Mark.lean#L36)

```lean
∀ (m : Audit.Marked), List.countP (fun x => !x) (Audit.Cut.markSlots m) = m.cost
```

### 0102 · [Audit.Cut.part_cost](../MCSPAudit/Mark.lean#L43)

```lean
∀ (p : Audit.Part), List.countP (fun x => !x) (Audit.Cut.partSlots p) = p.cost
```

### 0103 · [Audit.Cut.forest_cost](../MCSPAudit/Mark.lean#L49)

```lean
∀ (f : Audit.Forest), List.countP (fun x => !x) (Audit.Cut.layout f) = f.cost
```

### 0104 · [Audit.Cut.signed_val](../MCSPAudit/Mark.lean#L55)

```lean
∀ (s : Audit.Side) (b : Bool) (y : Audit.Bits),
  (Audit.Cut.signed s b).eval y = (s.eval y ^^ b)
```

### 0105 · [Audit.Cut.signed_slots](../MCSPAudit/Mark.lean#L58)

```lean
∀ (s : Audit.Side) (b : Bool),
  Audit.Cut.sideSlots (Audit.Cut.signed s b) = Audit.Cut.sideSlots s
```

### 0106 · [Audit.Cut.extend_val](../MCSPAudit/Mark.lean#L69)

```lean
∀ (k : Bool) (s : Audit.Side) (b : Bool) (m : Audit.Marked) (y : Audit.Bits),
  Audit.Marked.eval y (Audit.Cut.extendM k s b m) =
    Audit.Cut.logic k (s.eval y) (Audit.Marked.eval y m ^^ b)
```

### 0107 · [Audit.Cut.extend_slots](../MCSPAudit/Mark.lean#L74)

```lean
∀ (k : Bool) (s : Audit.Side) (b : Bool) (m : Audit.Marked),
  Audit.Cut.markSlots (Audit.Cut.extendM k s b m) =
    k :: (Audit.Cut.sideSlots s ++ Audit.Cut.markSlots m)
```

### 0108 · [Audit.Cut.View.flip_val](../MCSPAudit/Mark.lean#L91)

```lean
∀ (y : Audit.Bits) (b : Bool) (v : Audit.Cut.View),
  Audit.Cut.View.eval y (Audit.Cut.View.flip b v) = (Audit.Cut.View.eval y v ^^ b)
```

### 0109 · [Audit.Cut.View.flip_slots](../MCSPAudit/Mark.lean#L94)

```lean
∀ (b : Bool) (v : Audit.Cut.View), (Audit.Cut.View.flip b v).slots = v.slots
```

### 0110 · [Audit.Cut.flat_spec](../MCSPAudit/Mark.lean#L110)

```lean
∀ (k : Bool) (l r : Audit.Side) (y : Audit.Bits),
  Audit.Cut.View.eval y (Audit.Cut.flatPair k l r).fst =
      Audit.Cut.logic k (l.eval y) (r.eval y) ∧
    (Audit.Cut.flatPair k l r).fst.slots =
      k ::
        Audit.Cut.order (Audit.Cut.flatPair k l r).snd (Audit.Cut.sideSlots l)
          (Audit.Cut.sideSlots r)
```

### 0111 · [Audit.Cut.merge_spec](../MCSPAudit/Mark.lean#L136)

```lean
∀ (k : Bool) (l r : Audit.Cut.View) (y : Audit.Bits),
  Audit.Cut.View.eval y (Audit.Cut.merge k l r).fst =
      Audit.Cut.logic k (Audit.Cut.View.eval y l) (Audit.Cut.View.eval y r) ∧
    (Audit.Cut.merge k l r).fst.slots =
      k :: Audit.Cut.order (Audit.Cut.merge k l r).snd l.slots r.slots
```

## Normalize

[Module](../MCSPAudit/Normalize.lean) · 5 named theorems

### 0112 · [Audit.Cut.sixteen](../MCSPAudit/Normalize.lean#L27)

```lean
∀ (f : Bool → Bool → Bool),
  ∃ k s t a b c, ∀ (x y : Bool), Audit.Cut.formula k s t a b c x y = f x y
```

### 0113 · [Audit.Cut.one_op](../MCSPAudit/Normalize.lean#L40)

```lean
∀ (g : Audit.Cut.Binary),
  ∃ q,
    q.dst = g.dst ∧
      (q.left.src = g.left ∨ q.left.src = g.right) ∧
        (q.right.src = g.left ∨ q.right.src = g.right) ∧
          ∀ (x : Audit.Bits), Audit.Program.step q x = g.step x
```

### 0114 · [Audit.Cut.normal_len](../MCSPAudit/Normalize.lean#L56)

```lean
∀ (p : List Audit.Cut.Binary), (Audit.Cut.normal p).length = p.length
```

### 0115 · [Audit.Cut.normal_run](../MCSPAudit/Normalize.lean#L57)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Cut.Binary) (x : Audit.Bits),
  Audit.Program.run o (Audit.Cut.normal p) x = Audit.Cut.original o p x
```

### 0116 · [Audit.Cut.arbitrary](../MCSPAudit/Normalize.lean#L68)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Cut.Binary) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      have q := Audit.Cut.normal p;
      have f := Audit.Cut.compile o q adv B x;
      have ids := Audit.Cut.traceIds x (Audit.Cut.prepared o q adv B);
      (List.map Prod.fst ids).Perm (List.range' 0 p.length) ∧
        (List.map Prod.fst ids).Nodup ∧
          List.map Prod.snd ids = Audit.Cut.layout f ∧
            f.cost = Audit.Program.xors q ∧
              f.cost + Audit.Program.ands q = p.length ∧
                ∀ (R : Audit.Reducer) (y : Audit.Bits),
                  Audit.Agree x y (R.keep (f.rows R x)) →
                    Audit.Cut.original o p y = Audit.Cut.original o p x
```

## Physical

[Module](../MCSPAudit/Physical.lean) · 10 named theorems

### 0117 · [Audit.Cut.size_cuts](../MCSPAudit/Physical.lean#L15)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    Audit.Cut.Bounded B (Audit.Cut.prepared o p adv B) ∧
      B * ((Audit.Cut.prepared o p adv B).length - List.length (Audit.Cut.initial o p adv)) ≤
        p.length
```

### 0118 · [Audit.Cut.exact_of_trace](../MCSPAudit/Physical.lean#L40)

```lean
∀ (p : List Audit.Program.Op) (f : Audit.Forest) (ts : List Audit.Cut.Tag),
  List.map Prod.snd ts = Audit.Cut.layout f →
    ts.Perm (Audit.Cut.source p 0) → Audit.Cut.Exact p f ts
```

### 0119 · [Audit.Cut.physical](../MCSPAudit/Physical.lean#L54)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      Audit.Cut.Exact p (Audit.Cut.compile o p adv B x)
        (Audit.Cut.traceIds x (Audit.Cut.prepared o p adv B))
```

### 0120 · [Audit.Cut.preserve](../MCSPAudit/Physical.lean#L60)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    ∀ (x y : Audit.Bits),
      (∀ (part : Audit.Part),
          part ∈ Audit.Cut.compile o p adv B x → Audit.Part.holds x y part) →
        Audit.Program.run o p y = Audit.Program.run o p x
```

### 0121 · [Audit.Cut.affine_preserves](../MCSPAudit/Physical.lean#L67)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    ∀ (R : Audit.Reducer) (x y : Audit.Bits),
      Audit.Agree x y (R.keep ((Audit.Cut.compile o p adv B x).rows R x)) →
        Audit.Program.run o p y = Audit.Program.run o p x
```

### 0122 · [Audit.Cut.restore](../MCSPAudit/Physical.lean#L80)

```lean
∀ (x y : Audit.Bits) (f : Audit.Forest),
  (∀ (a : Audit.Part), a ∈ Audit.Cut.prune x f → Audit.Part.holds x y a) →
    ∀ (a : Audit.Part), a ∈ f → Audit.Part.holds x y a
```

### 0123 · [Audit.Cut.cheaper](../MCSPAudit/Physical.lean#L88)

```lean
∀ (x : Audit.Bits) (f : Audit.Forest), Audit.Forest.cost (Audit.Cut.prune x f) ≤ f.cost
```

### 0124 · [Audit.Cut.physical_reduced](../MCSPAudit/Physical.lean#L99)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      Audit.Forest.cost (Audit.Cut.reduced o p adv B x) + Audit.Program.ands p ≤ p.length
```

### 0125 · [Audit.Cut.glue_reduced](../MCSPAudit/Physical.lean#L107)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      Audit.Program.run o p x = true →
        ∀ (y : Audit.Bits),
          (∀ (a : Audit.Part), a ∈ Audit.Cut.reduced o p adv B x → Audit.Part.holds x y a) →
            Audit.Program.run o p y = true
```

### 0126 · [Audit.Cut.anchored](../MCSPAudit/Physical.lean#L114)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    ∀ (A : List Audit.Bits) (ids : List Nat) (b : Nat),
      (Audit.Local A ids fun x => Audit.Program.run o p x = true) →
        A.length ≤ 2 ^ b →
          ids.Nodup →
            ∀ (x : Audit.Bits),
              x ∈ A →
                Audit.Program.run o p x = true →
                  ∀ (R : Audit.Reducer),
                    2 * ids.length + Audit.Program.ands p ≤
                      p.length + 2 * b +
                            3 * Audit.Forest.comparisons (Audit.Cut.reduced o p adv B x) +
                          22 * Audit.Forest.marks (Audit.Cut.reduced o p adv B x) +
                        2 * Audit.Forest.extra (Audit.Cut.reduced o p adv B x) R x
```

## Register

[Module](../MCSPAudit/Register.lean) · 7 named theorems

### 0127 · [Audit.Cut.register_spec](../MCSPAudit/Register.lean#L17)

```lean
∀ (t : Audit.Cut.Raw) (h : Audit.Guards.Tests),
  List.map Prod.snd (Audit.Cut.register t h) = Audit.Cut.slots t h ∧
    List.map Prod.fst (Audit.Cut.register t h) =
      List.map Prod.fst (List.filter Prod.snd t.tags)
```

### 0128 · [Audit.Cut.book_spec](../MCSPAudit/Register.lean#L27)

```lean
∀ (ts : Audit.Cut.Grove),
  List.map Prod.snd (Audit.Cut.book ts) = Audit.Cut.pool ts ∧
    List.map Prod.fst (Audit.Cut.book ts) =
      List.map Prod.fst (List.filter Prod.snd (Audit.Cut.inventory ts))
```

### 0129 · [Audit.Cut.relabel](../MCSPAudit/Register.lean#L39)

```lean
∀ {α β : Type} (f : α → β) (xs : List β) (ys : List α),
  xs.Perm (List.map f ys) → ∃ zs, zs.Perm ys ∧ List.map f zs = xs
```

### 0130 · [Audit.Cut.prepared_perm](../MCSPAudit/Register.lean#L58)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B → (Audit.Cut.inventory (Audit.Cut.prepared o p adv B)).Perm (Audit.Cut.source p 0)
```

### 0131 · [Audit.Cut.slot_count](../MCSPAudit/Register.lean#L62)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B → (Audit.Cut.pool (Audit.Cut.prepared o p adv B)).length = Audit.Program.ands p
```

### 0132 · [Audit.Cut.distinct_charges](../MCSPAudit/Register.lean#L73)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      ∃ bs,
        List.Perm bs (Audit.Cut.book (Audit.Cut.prepared o p adv B)) ∧
          (List.map Prod.fst bs).Nodup ∧
            (List.map Prod.fst bs).Perm
                (List.map Prod.fst (List.filter Prod.snd (Audit.Cut.source p 0))) ∧
              Audit.Guards.Fits x (Audit.Guards.receipts x (Audit.Cut.reduced o p adv B x))
                (List.map Prod.snd bs)
```

### 0133 · [Audit.Cut.reduced_route](../MCSPAudit/Register.lean#L93)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (adv : Audit.Cut.Advice) {B : Nat},
  0 < B →
    ∀ (x : Audit.Bits),
      Audit.Cut.Cover x (Audit.Guards.receipts x (Audit.Cut.reduced o p adv B x))
        (Audit.Cut.pool (Audit.Cut.prepared o p adv B))
```

## Routing

[Module](../MCSPAudit/Routing.lean) · 7 named theorems

### 0134 · [Audit.Guards.automatic](../MCSPAudit/Routing.lean#L14)

```lean
∀ (Ω : List Audit.Bits) (fs : List Audit.Guards.Frame),
  Audit.Guards.Eligible Ω (Audit.Guards.ticket Ω fs)
```

### 0135 · [Audit.Guards.good_append](../MCSPAudit/Routing.lean#L29)

```lean
∀ (x : Audit.Bits) (l r : List Audit.Guards.Tests),
  Audit.Guards.Good x (l ++ r) ↔ Audit.Guards.Good x l ∧ Audit.Guards.Good x r
```

### 0136 · [Audit.Guards.path_valid](../MCSPAudit/Routing.lean#L34)

```lean
∀ (x : Audit.Bits) (p : Audit.Path), Audit.Guards.Good x (Audit.Guards.pathBills x p)
```

### 0137 · [Audit.Guards.tree_valid](../MCSPAudit/Routing.lean#L37)

```lean
∀ (x : Audit.Bits) (m : Audit.Marked),
  Audit.Marked.tails Audit.Guards.topDown x m ≤ (Audit.Guards.treeBills x m).length ∧
    Audit.Guards.Good x (Audit.Guards.treeBills x m)
```

### 0138 · [Audit.Guards.valid](../MCSPAudit/Routing.lean#L46)

```lean
∀ (x : Audit.Bits) (f : Audit.Forest),
  f.extra Audit.Guards.topDown x ≤ (Audit.Guards.receipts x f).length ∧
    Audit.Guards.Good x (Audit.Guards.receipts x f)
```

### 0139 · [Audit.Guards.pay](../MCSPAudit/Routing.lean#L66)

```lean
∀ (x : Audit.Bits) (Ω : List Audit.Bits) {ts : List Audit.Guards.Tests}
  {fs : Audit.Guards.Slots},
  Audit.Guards.Fits x ts fs →
    Audit.Guards.Good x ts →
      (∀ (f : List Audit.Guards.Frame),
          f ∈ fs → Audit.Guards.Rich Ω (Audit.Guards.before none f)) →
        ts.length ≤ Audit.Guards.charges (List.map (Audit.Guards.ticket Ω) fs) x
```

### 0140 · [Audit.Guards.routedSix](../MCSPAudit/Routing.lean#L85)

```lean
∀ (Ω A : List Audit.Bits) (ids : List Nat) (acc : Audit.Bits → Prop)
  (f : Audit.Bits → Audit.Forest) (fs : Audit.Guards.Slots) (u : Audit.Bits → Nat)
  (N a S p b H J original τ : Nat),
  Audit.Guards.Uniform Ω →
    Ω ⊆ A →
      Audit.Local A ids acc →
        A.length ≤ 2 ^ b →
          ids.Nodup →
            N ≤ ids.length + p →
              (∀ (x : Audit.Bits),
                  x ∈ Ω →
                    ∀ (y : Audit.Bits),
                      (∀ (part : Audit.Part), part ∈ f x → Audit.Part.holds x y part) →
                        acc y) →
                (∀ (x : Audit.Bits), x ∈ Ω → (f x).cost + a ≤ S) →
                  List.length fs ≤ a →
                    (∀ (z : List Audit.Guards.Frame),
                        z ∈ fs → Audit.Guards.Rich Ω (Audit.Guards.before none z)) →
                      (∀ (x : Audit.Bits),
                          x ∈ Ω →
                            ∃ ls,
                              List.Perm ls fs ∧
                                Audit.Guards.Fits x (Audit.Guards.receipts x (f x)) ls) →
                        Audit.RepairData Ω f u H J original →
                          Ω.length * J ≤ 2 * (Ω.length * τ) + 16 * Audit.total Ω u →
                            7 * (Ω.length * a) + 16 * (Ω.length * N) ≤
                              8 *
                                (Ω.length * S + 2 * (Ω.length * p + Ω.length * b) +
                                        3 * Ω.length +
                                      25 * (Ω.length * H) +
                                    44 * (Ω.length * τ) +
                                  423 * Audit.total Ω u)
```

## Select

[Module](../MCSPAudit/Select.lean) · 11 named theorems

### 0141 · [Audit.Guards.selection](../MCSPAudit/Select.lean#L14)

```lean
∀ (rs : Audit.Rows),
  List.Sublist (Audit.Guards.greedy rs) rs ∧
    ∀ (x y : Audit.Bits), Audit.Agree x y (Audit.Guards.greedy rs) → Audit.Agree x y rs
```

### 0142 · [Audit.Guards.rev_agree](../MCSPAudit/Select.lean#L30)

```lean
∀ (x y : Audit.Bits) (rs : Audit.Rows), Audit.Agree x y (List.reverse rs) ↔ Audit.Agree x y rs
```

### 0143 · [Audit.Guards.rich_of_coords](../MCSPAudit/Select.lean#L44)

```lean
∀ (Ω : List Audit.Bits) (t : Audit.Guards.Tests),
  (∀ (x : Audit.Bits),
      ∃ y, y ∈ Ω ∧ ∀ (i : Nat), i ∈ List.flatMap Audit.Side.row t → x i = y i) →
    Audit.Guards.Rich Ω t
```

### 0144 · [Audit.Guards.rich_mono](../MCSPAudit/Select.lean#L59)

```lean
∀ {Ω : List Audit.Bits} {t u : Audit.Guards.Tests},
  Audit.Guards.Rich Ω t → u ⊆ t → Audit.Guards.Rich Ω u
```

### 0145 · [Audit.Guards.ready_of_kept](../MCSPAudit/Select.lean#L67)

```lean
∀ {Ω : List Audit.Bits} {t : Audit.Guards.Tests},
  Audit.Guards.Rich Ω t → ∀ (n : Nat), n ≤ Audit.Guards.kept t → Audit.Guards.Ready Ω n t
```

### 0146 · [Audit.Guards.visited_rows](../MCSPAudit/Select.lean#L105)

```lean
∀ (x : Audit.Bits) (p : Audit.Path),
  List.map Audit.Side.row (Audit.Guards.visited x p) = List.reverse (Audit.Path.locks x p)
```

### 0147 · [Audit.Guards.enough](../MCSPAudit/Select.lean#L120)

```lean
∀ (t : Audit.Guards.Tests), Audit.Guards.kept t ≤ 4 + (Audit.Guards.bills t).length
```

### 0148 · [Audit.Guards.extra_le](../MCSPAudit/Select.lean#L130)

```lean
∀ (x : Audit.Bits) (p : Audit.Path),
  Audit.Path.extra Audit.Guards.topDown x p ≤
    (Audit.Guards.bills (Audit.Guards.visited x p)).length
```

### 0149 · [Audit.Guards.visited_pass](../MCSPAudit/Select.lean#L137)

```lean
∀ (x : Audit.Bits) (p : Audit.Path),
  Audit.Guards.pass (List.tail (Audit.Guards.visited x p)) x = true
```

### 0150 · [Audit.Guards.bills_ok](../MCSPAudit/Select.lean#L150)

```lean
∀ (x : Audit.Bits) (t u : Audit.Guards.Tests),
  u ∈ Audit.Guards.bills t →
    Audit.Guards.pass (List.tail t) x = true →
      u ⊆ t ∧ 4 ≤ Audit.Guards.kept u ∧ Audit.Guards.pass u x = true
```

### 0151 · [Audit.Guards.charge_ready](../MCSPAudit/Select.lean#L170)

```lean
∀ (Ω : List Audit.Bits) (x : Audit.Bits) (p : Audit.Path) (u : Audit.Guards.Tests),
  Audit.Guards.Rich Ω (Audit.Guards.visited x p) →
    u ∈ Audit.Guards.bills (Audit.Guards.visited x p) →
      Audit.Guards.Ready Ω 4 u ∧ Audit.Guards.pass u x = true
```

## Static

[Module](../MCSPAudit/Static.lean) · 10 named theorems

### 0152 · [Audit.Cut.flat_children](../MCSPAudit/Static.lean#L6)

```lean
∀ (i : Nat) (g : Audit.Program.Op) (a b : Audit.Cut.Labeled) (s : Audit.Side),
  (Audit.Cut.combine i g a b).v = Audit.Cut.View.flat s →
    (∃ l, a.v = Audit.Cut.View.flat l) ∧ ∃ r, b.v = Audit.Cut.View.flat r
```

### 0153 · [Audit.Cut.rigid](../MCSPAudit/Static.lean#L13)

```lean
∀ (t : Audit.Cut.Raw) (x y : Audit.Bits) (s u : Audit.Side),
  (Audit.Cut.lower x t).v = Audit.Cut.View.flat s →
    (Audit.Cut.lower y t).v = Audit.Cut.View.flat u → s = u
```

### 0154 · [Audit.Cut.fixed_eq](../MCSPAudit/Static.lean#L36)

```lean
∀ (t : Audit.Cut.Raw) (x : Audit.Bits) (s : Audit.Side),
  (Audit.Cut.lower x t).v = Audit.Cut.View.flat s → Audit.Cut.fixedSide t = s
```

### 0155 · [Audit.Cut.matches_side](../MCSPAudit/Static.lean#L46)

```lean
∀ (t : Audit.Cut.Raw) (x : Audit.Bits) (sign : Bool),
  Audit.Cut.Matches (Audit.Cut.View.flip sign (Audit.Cut.lower x t).v)
    (Audit.Cut.signed (Audit.Cut.fixedSide t) sign)
```

### 0156 · [Audit.Cut.flat_support](../MCSPAudit/Static.lean#L56)

```lean
∀ (x : Audit.Bits) (h : Audit.Guards.Tests) (fs : Audit.Guards.Slots) (k : Bool)
  (l r : Audit.Side), Audit.Cut.Supports x h fs (Audit.Cut.flatPair k l r).fst
```

### 0157 · [Audit.Cut.merge_support](../MCSPAudit/Static.lean#L71)

```lean
∀ (x : Audit.Bits) (h : Audit.Guards.Tests) (k : Bool) (l r : Audit.Cut.View)
  (a b : Audit.Side) (ls rs : Audit.Guards.Slots),
  Audit.Cut.Matches l a →
    Audit.Cut.Matches r b →
      Audit.Cut.Supports x (Audit.Cut.down k b h) ls l →
        Audit.Cut.Supports x (Audit.Cut.down k a h) rs r →
          Audit.Cut.Supports x h (Audit.Cut.own k h ++ ls ++ rs) (Audit.Cut.merge k l r).fst
```

### 0158 · [Audit.Cut.support](../MCSPAudit/Static.lean#L114)

```lean
∀ (x : Audit.Bits) (t : Audit.Cut.Raw) (h : Audit.Guards.Tests),
  Audit.Cut.Supports x h (Audit.Cut.slots t h) (Audit.Cut.lower x t).v
```

### 0159 · [Audit.Cut.route_part](../MCSPAudit/Static.lean#L141)

```lean
∀ (x : Audit.Bits) (p : Audit.Cut.Piece),
  Audit.Cut.Cover x (Audit.Guards.partBills x (Audit.Cut.emit x p)) (Audit.Cut.slots p.fst [])
```

### 0160 · [Audit.Cut.route](../MCSPAudit/Static.lean#L151)

```lean
∀ (x : Audit.Bits) (ts : Audit.Cut.Grove),
  Audit.Cut.Cover x (Audit.Guards.receipts x (Audit.Cut.forest x ts)) (Audit.Cut.pool ts)
```

### 0161 · [Audit.Cut.same_bills](../MCSPAudit/Static.lean#L157)

```lean
∀ (x : Audit.Bits) (f : Audit.Forest),
  Audit.Guards.receipts x (Audit.Cut.prune x f) = Audit.Guards.receipts x f
```

## Trees

[Module](../MCSPAudit/Trees.lean) · 20 named theorems

### 0162 · [Audit.parity_append](../MCSPAudit/Trees.lean#L16)

```lean
∀ (x : Audit.Bits) (a b : Audit.Row),
  Audit.parity x (a ++ b) = (Audit.parity x a ^^ Audit.parity x b)
```

### 0163 · [Audit.agree_append](../MCSPAudit/Trees.lean#L24)

```lean
∀ (x y : Audit.Bits) (a b : Audit.Rows),
  Audit.Agree x y (a ++ b) ↔ Audit.Agree x y a ∧ Audit.Agree x y b
```

### 0164 · [Audit.agree_cons](../MCSPAudit/Trees.lean#L28)

```lean
∀ (x y : Audit.Bits) (r : Audit.Row) (rs : Audit.Rows),
  Audit.Agree x y (r :: rs) ↔ Audit.parity x r = Audit.parity y r ∧ Audit.Agree x y rs
```

### 0165 · [Audit.load_append](../MCSPAudit/Trees.lean#L34)

```lean
∀ (a b : Audit.Rows), Audit.load (a ++ b) = Audit.load a + Audit.load b
```

### 0166 · [Audit.load_cons](../MCSPAudit/Trees.lean#L36)

```lean
∀ (r : Audit.Row) (a : Audit.Rows), Audit.load (r :: a) = List.length r + Audit.load a
```

### 0167 · [Audit.Side.size](../MCSPAudit/Trees.lean#L67)

```lean
∀ (t : Audit.Side), List.length t.row ≤ t.cost + 1
```

### 0168 · [Audit.Side.stable](../MCSPAudit/Trees.lean#L70)

```lean
∀ {t : Audit.Side} {x y : Audit.Bits},
  Audit.parity x t.row = Audit.parity y t.row → t.eval x = t.eval y
```

### 0169 · [Audit.Path.offset](../MCSPAudit/Trees.lean#L106)

```lean
∀ (x y : Audit.Bits) (b : Bool) (p : Audit.Path),
  Audit.Agree x y (Audit.Path.locks x p) →
    (Audit.Path.out x b p ^^ Audit.Path.out y b p) =
      (Audit.parity x (Audit.Path.sumRow x p) ^^ Audit.parity y (Audit.Path.sumRow x p))
```

### 0170 · [Audit.Path.stable](../MCSPAudit/Trees.lean#L130)

```lean
∀ {x y : Audit.Bits} {b c : Bool} (p : Audit.Path),
  b = c → Audit.Agree x y (Audit.Path.rows x p) → Audit.Path.out x b p = Audit.Path.out y c p
```

### 0171 · [Audit.Path.payment](../MCSPAudit/Trees.lean#L138)

```lean
∀ (x : Audit.Bits) (p : Audit.Path),
  List.length (Audit.Path.sumRow x p) + Audit.load (Audit.Path.locks x p) ≤
    p.cost + List.length (Audit.Path.locks x p)
```

### 0172 · [Audit.Path.rowPayment](../MCSPAudit/Trees.lean#L151)

```lean
∀ (x : Audit.Bits) (p : Audit.Path),
  Audit.load (Audit.Path.rows x p) ≤ p.cost + 2 * (Audit.Path.rows x p).length
```

### 0173 · [Audit.excess_append](../MCSPAudit/Trees.lean#L167)

```lean
∀ (a b : Audit.Rows), Audit.excess (a ++ b) = Audit.excess a + Audit.excess b
```

### 0174 · [Audit.excess_cons](../MCSPAudit/Trees.lean#L169)

```lean
∀ (r : Audit.Row) (a : Audit.Rows), Audit.excess (r :: a) = List.length r - 2 + Audit.excess a
```

### 0175 · [Audit.excess_mono](../MCSPAudit/Trees.lean#L172)

```lean
∀ {ss rs : Audit.Rows}, List.Sublist ss rs → Audit.excess ss ≤ Audit.excess rs
```

### 0176 · [Audit.totalPayment](../MCSPAudit/Trees.lean#L179)

```lean
∀ (rs : Audit.Rows), Audit.load rs ≤ Audit.excess rs + 2 * List.length rs
```

### 0177 · [Audit.Path.strong](../MCSPAudit/Trees.lean#L184)

```lean
∀ (x : Audit.Bits) (p : Audit.Path),
  List.length (Audit.Path.sumRow x p) + Audit.excess (Audit.Path.locks x p) ≤ p.cost
```

### 0178 · [Audit.Path.paid](../MCSPAudit/Trees.lean#L201)

```lean
∀ (R : Audit.Reducer) (x : Audit.Bits) (p : Audit.Path),
  Audit.excess (Audit.Path.selected R x p) ≤ p.cost ∧
    List.length (Audit.Path.selected R x p) ≤ 5 + Audit.Path.extra R x p
```

### 0179 · [Audit.Path.valid](../MCSPAudit/Trees.lean#L206)

```lean
∀ (R : Audit.Reducer) {x y : Audit.Bits} (p : Audit.Path) {a b : Bool},
  a = b →
    Audit.Agree x y (Audit.Path.selected R x p) → Audit.Path.out x a p = Audit.Path.out y b p
```

### 0180 · [Audit.Marked.valid](../MCSPAudit/Trees.lean#L239)

```lean
∀ (R : Audit.Reducer) (x y : Audit.Bits) (t : Audit.Marked),
  Audit.Agree x y (Audit.Marked.rows R x t) → Audit.Marked.eval x t = Audit.Marked.eval y t
```

### 0181 · [Audit.Marked.payment](../MCSPAudit/Trees.lean#L252)

```lean
∀ (R : Audit.Reducer) (x : Audit.Bits) (t : Audit.Marked),
  Audit.excess (Audit.Marked.rows R x t) ≤ t.cost ∧
    List.length (Audit.Marked.rows R x t) + 5 ≤ 12 * t.marks + Audit.Marked.tails R x t
```
