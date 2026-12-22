import Mathlib

/-!
# Local primitives, periods, and global primitives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12: the topological
part of the uniformization theorem in genus zero for the domain components.

A closed real `1`-form on a space `C` is given by its local primitives: functions `F_y : C → ℝ`,
one for each `y ∈ C`, such that for `z` near `y` the difference `F_y - F_z` is constant near `z`
(`P1utCo`).  A primitive along a map `φ : K → C` is a function `g` on `K` which near each `t`
differs from `F_{φ(t)} ∘ φ` by a constant (`P1utLift`).

* `P1utLift.sub_const`: two primitives along a map of a connected space differ by a constant;
* `p1utZ`, `p1ut_cov`: the covering space `C × ℝ` of the values of the local primitives;
* **`p1utPer`**: the periods, a homomorphism `π₁(C, x) → ℝ`; `p1ut_per_eq`: the period of a loop is
  the increment of a primitive along it; `p1ut_per_comb`: the periods depend linearly on `F`;
* **`p1ut_primitive`**: if all periods are zero there is a primitive on `C`.
-/

set_option linter.unusedSectionVars false

open scoped Topology unitInterval
open Set Function Filter

noncomputable section

namespace GWMemoir

variable {C : Type*} [TopologicalSpace C]

/-! ## 1. Local primitives and primitives along a map -/

/-- **Local primitives of a closed `1`-form**: for `z` near `y` the difference `F_y - F_z` is
constant near `z`. -/
def P1utCo (F : C → C → ℝ) : Prop :=
  ∀ y, ∀ᶠ z in 𝓝 y, ∀ᶠ w in 𝓝 z, F y w - F z w = F y z - F z z

/-- **A primitive along `φ : K → C`**: near each `t` it differs from `F_{φ(t)} ∘ φ` by a
constant. -/
def P1utLift {K : Type*} [TopologicalSpace K] (F : C → C → ℝ) (φ : K → C) (g : K → ℝ) : Prop :=
  ∀ t, ∀ᶠ s in 𝓝 t, g s - F (φ t) (φ s) = g t - F (φ t) (φ t)

section Lift

variable {K : Type*} [TopologicalSpace K] {F F' : C → C → ℝ} {φ : K → C} {g g' : K → ℝ}

lemma P1utCo.comb (h : P1utCo F) (h' : P1utCo F') (a b : ℝ) :
    P1utCo fun y w => a * F y w + b * F' y w := fun y => by
  filter_upwards [h y, h' y] with z h1 h2
  filter_upwards [h1, h2] with w h3 h4
  linear_combination a * h3 + b * h4

lemma P1utLift.comb (h : P1utLift F φ g) (h' : P1utLift F' φ g') (a b : ℝ) :
    P1utLift (fun y w => a * F y w + b * F' y w) φ fun t => a * g t + b * g' t := fun t => by
  filter_upwards [h t, h' t] with s h1 h2
  linear_combination a * h1 + b * h2

/-- Two primitives along a map of a connected space differ by a constant. -/
theorem P1utLift.sub_const [PreconnectedSpace K] (h : P1utLift F φ g) (h' : P1utLift F φ g')
    (s t : K) : g s - g t = g' s - g' t := by
  have hl : IsLocallyConstant fun t => g t - g' t :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      filter_upwards [h t, h' t] with s h1 h2
      linear_combination h1 - h2
  have := hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ s) (mem_univ t)
  linarith

end Lift

/-! ## 2. The covering space of values -/

/-- The real line with the discrete topology. -/
@[ext] structure P1utR where
  /-- The real number. -/
  val : ℝ

instance : TopologicalSpace P1utR := ⊥

instance : DiscreteTopology P1utR := ⟨rfl⟩

lemma p1ut_ev_eq {K : Type*} [TopologicalSpace K] {f : K → P1utR} {t : K}
    (hf : ContinuousAt f t) : ∀ᶠ s in 𝓝 t, f s = f t :=
  hf.preimage_mem_nhds (by rw [nhds_discrete]; exact mem_pure.2 rfl : {f t} ∈ 𝓝 (f t))

/-- The open set of points near which `F_y - F_z` is constant. -/
def p1utU (F : C → C → ℝ) (y : C) : Set C :=
  interior {z | ∀ᶠ w in 𝓝 z, F y w - F z w = F y z - F z z}

lemma p1ut_U {F : C → C → ℝ} {y z : C} (h : z ∈ p1utU F y) :
    ∀ᶠ w in 𝓝 z, F y w - F z w = F y z - F z z := by
  have h1 := interior_subset (s := {z | ∀ᶠ w in 𝓝 z, F y w - F z w = F y z - F z z}) h
  exact h1

lemma p1ut_mem_U {F : C → C → ℝ} (h : P1utCo F) (y : C) : y ∈ p1utU F y :=
  mem_interior_iff_mem_nhds.2 (h y)

/-- The covering space of the pairs of a point `z` and a value at `z`; the coordinate of the value
`c` at `z` in the patch of `y` is `c - F_y(z)`. -/
def p1utZ {F : C → C → ℝ} (h : P1utCo F) : FiberBundleCore C C P1utR where
  baseSet := p1utU F
  isOpen_baseSet _ := isOpen_interior
  indexAt := id
  mem_baseSet_at := p1ut_mem_U h
  coordChange y y' z v := ⟨v.val + F y z - F y' z⟩
  coordChange_self y z _ v := by ext; dsimp only; ring
  continuousOn_coordChange y y' := by
    rintro ⟨z, v⟩ ⟨⟨h1, h2⟩, -⟩
    refine ContinuousAt.continuousWithinAt (continuousAt_const.congr
      (f := fun _ => (⟨v.val + F y z - F y' z⟩ : P1utR)) ?_)
    have h3 : ∀ᶠ p : C × P1utR in 𝓝 (z, v), p.2 = v :=
      p1ut_ev_eq (f := fun p : C × P1utR => p.2) (t := (z, v)) continuousAt_snd
    have h7 : ∀ᶠ w in 𝓝 z, F y w - F y' w = F y z - F y' z := by
      filter_upwards [p1ut_U h1, p1ut_U h2] with w h5 h6
      linear_combination h5 - h6
    have h4 : ∀ᶠ p : C × P1utR in 𝓝 (z, v), F y p.1 - F y' p.1 = F y z - F y' z :=
      (continuousAt_fst (p := (z, v))).eventually h7
    filter_upwards [h3, h4] with p h5 h6
    rw [h5]
    ext
    dsimp only
    linear_combination -h6
  coordChange_comp y y' y'' z _ v := by
    ext
    dsimp only
    ring

section Cover

variable {F : C → C → ℝ} (h : P1utCo F)

lemma p1ut_cov : IsCoveringMap (p1utZ h).proj :=
  FiberBundle.isCoveringMap (F := P1utR) (E := (p1utZ h).Fiber)

/-- The value of a point of the covering space. -/
def p1utV (e : (p1utZ h).TotalSpace) : ℝ := P1utR.val e.2 + F e.1 e.1

/-- The point of the covering space with the value `c` at `z`. -/
def p1utE (z : C) (c : ℝ) : (p1utZ h).TotalSpace := ⟨z, (⟨c - F z z⟩ : P1utR)⟩

lemma p1ut_V_E (z : C) (c : ℝ) : p1utV h (p1utE h z c) = c := by
  change c - F z z + F z z = c
  ring

lemma p1ut_ext {e e' : (p1utZ h).TotalSpace} (h1 : e.1 = e'.1) (h2 : p1utV h e = p1utV h e') :
    e = e' := by
  obtain ⟨z, v⟩ := e
  obtain ⟨z', v'⟩ := e'
  obtain rfl : z = z' := h1
  congr 1
  exact P1utR.ext (add_right_cancel (b := F z z) h2)

/-- The values of a continuous map to the covering space are a primitive along its projection. -/
lemma p1ut_lift_of_cont {K : Type*} [TopologicalSpace K] {Γ : K → (p1utZ h).TotalSpace}
    (hΓ : Continuous Γ) {φ : K → C} (hp : (p1utZ h).proj ∘ Γ = φ) :
    P1utLift F φ fun t => p1utV h (Γ t) := by
  subst hp
  intro t
  set y := (Γ t).1 with hy
  have hs : Γ t ∈ ((p1utZ h).localTriv y).source :=
    ((p1utZ h).mem_localTriv_source y _).2 (p1ut_mem_U h y)
  have hc : ContinuousAt (fun s => ((p1utZ h).localTriv y (Γ s)).2) t :=
    continuousAt_snd.comp ((((p1utZ h).localTriv y).toOpenPartialHomeomorph.continuousAt hs).comp
      hΓ.continuousAt)
  have he : ∀ᶠ s in 𝓝 t, ((p1utZ h).localTriv y (Γ s)).2 = ((p1utZ h).localTriv y (Γ t)).2 :=
    p1ut_ev_eq hc
  filter_upwards [he] with s h1
  exact congrArg P1utR.val h1

end Cover

/-! ## 3. Periods -/

section Per

variable {F F' : C → C → ℝ} (h : P1utCo F) (h' : P1utCo F')

/-- There is a primitive along every path, with a given start value. -/
theorem p1ut_exists_lift {x y : C} (γ : Path x y) (c : ℝ) :
    ∃ g : I → ℝ, P1utLift F γ g ∧ g 0 = c ∧
      ∀ e : (p1utZ h).proj ⁻¹' {x}, p1utV h e = c →
        p1utV h ((p1ut_cov h).monodromy (Path.Homotopic.Quotient.mk γ) e) = g 1 := by
  have h0 : γ.toContinuousMap 0 = (p1utZ h).proj (p1utE h x c) := γ.source
  refine ⟨fun t => p1utV h ((p1ut_cov h).liftPath γ.toContinuousMap (p1utE h x c) h0 t),
    p1ut_lift_of_cont h (ContinuousMap.continuous _) ((p1ut_cov h).liftPath_lifts _ _ h0), ?_, ?_⟩
  · dsimp only
    rw [(p1ut_cov h).liftPath_zero, p1ut_V_E]
  · rintro ⟨e, he⟩ hv
    obtain rfl : e = p1utE h x c := p1ut_ext h he (hv.trans (p1ut_V_E h x c).symm)
    rfl

/-- The increment of a primitive along the paths of a homotopy class. -/
def p1utInc {x y : C} (q : Path.Homotopic.Quotient x y) : ℝ :=
  p1utV h ((p1ut_cov h).monodromy q ⟨p1utE h x 0, rfl⟩)

lemma p1ut_mono_V {x y : C} (q : Path.Homotopic.Quotient x y) (e : (p1utZ h).proj ⁻¹' {x}) :
    p1utV h ((p1ut_cov h).monodromy q e) = p1utV h e + p1utInc h q := by
  obtain ⟨γ⟩ := q
  obtain ⟨g, h1, h2, h3⟩ := p1ut_exists_lift h γ (p1utV h e)
  obtain ⟨g', h1', h2', h3'⟩ := p1ut_exists_lift h γ 0
  have e1 := h3 e rfl
  have e2 := h3' ⟨p1utE h x 0, rfl⟩ (p1ut_V_E h x 0)
  have e3 := h1.sub_const h1' 1 0
  have e4 : p1utInc h (Path.Homotopic.Quotient.mk γ) = g' 1 := e2
  change p1utV h ((p1ut_cov h).monodromy (Path.Homotopic.Quotient.mk γ) e) =
    p1utV h e + p1utInc h (Path.Homotopic.Quotient.mk γ)
  rw [e1, e4]
  linarith

/-- The increment is the one of any primitive along the path. -/
theorem p1ut_inc_eq {x y : C} (γ : Path x y) {g : I → ℝ} (hg : P1utLift F γ g) :
    p1utInc h (Path.Homotopic.Quotient.mk γ) = g 1 - g 0 := by
  obtain ⟨g', h1', h2', h3'⟩ := p1ut_exists_lift h γ 0
  have e2 : p1utInc h (Path.Homotopic.Quotient.mk γ) = g' 1 :=
    h3' ⟨p1utE h x 0, rfl⟩ (p1ut_V_E h x 0)
  have e3 := hg.sub_const h1' 1 0
  rw [e2]; linarith

lemma p1ut_inc_trans {x y z : C} (q : Path.Homotopic.Quotient x y)
    (q' : Path.Homotopic.Quotient y z) :
    p1utInc h (q.trans q') = p1utInc h q + p1utInc h q' := by
  rw [p1utInc, (p1ut_cov h).monodromy_trans_apply, p1ut_mono_V]
  rfl

lemma p1ut_inc_refl (x : C) : p1utInc h (Path.Homotopic.Quotient.refl x) = 0 := by
  rw [p1utInc, (p1ut_cov h).monodromy_refl]
  exact p1ut_V_E h x 0

/-- **The periods**: the homomorphism `π₁(C, x) → ℝ` of the increments along loops. -/
def p1utPer (x : C) : FundamentalGroup C x →* Multiplicative ℝ where
  toFun q := Multiplicative.ofAdd (p1utInc h (FundamentalGroup.toPath q))
  map_one' := congrArg Multiplicative.ofAdd (p1ut_inc_refl h x)
  map_mul' p q := by
    rw [← ofAdd_add]
    refine congrArg Multiplicative.ofAdd ?_
    exact (p1ut_inc_trans h (FundamentalGroup.toPath q) (FundamentalGroup.toPath p)).trans
      (add_comm _ _)

lemma p1ut_per_eq {x : C} (γ : Path x x) {g : I → ℝ} (hg : P1utLift F γ g) :
    (p1utPer h x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd = g 1 - g 0 :=
  p1ut_inc_eq h γ hg

/-- **The periods depend linearly on the form.** -/
theorem p1ut_per_comb (a b : ℝ) (x : C) (q : FundamentalGroup C x) :
    (p1utPer (h.comb h' a b) x q).toAdd =
      a * (p1utPer h x q).toAdd + b * (p1utPer h' x q).toAdd := by
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x x, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = q :=
    Quotient.exists_rep (FundamentalGroup.toPath q)
  obtain ⟨g, h1, -, -⟩ := p1ut_exists_lift h γ 0
  obtain ⟨g', h1', -, -⟩ := p1ut_exists_lift h' γ 0
  rw [p1ut_per_eq _ γ (h1.comb h1' a b), p1ut_per_eq _ γ h1, p1ut_per_eq _ γ h1']
  ring

/-- **Zero periods give a primitive.** -/
theorem p1ut_primitive [PathConnectedSpace C] [LocallyPathConnectedSpace C] (x : C)
    (h0 : ∀ q, (p1utPer h x q).toAdd = 0) : ∃ G : C → ℝ, P1utLift F id G := by
  have key : ∀ {y : C} (q q' : Path.Homotopic.Quotient x y), p1utInc h q = p1utInc h q' := by
    intro y q q'
    have h1 : p1utInc h (q.trans q'.symm) = 0 := h0 (FundamentalGroup.fromPath (q.trans q'.symm))
    have h2 : p1utInc h (q'.trans q'.symm) = 0 := h0 (FundamentalGroup.fromPath (q'.trans q'.symm))
    rw [p1ut_inc_trans] at h1 h2
    linarith
  obtain ⟨Γ, ⟨-, hΓ⟩, -⟩ := (p1ut_cov h).isLocalHomeomorph.existsUnique_continuousMap_lifts
    (ContinuousMap.id C) x (p1utE h x 0) rfl
    (fun γ hγ => by
      obtain ⟨Γ, h1, h2⟩ := (p1ut_cov h).exists_path_lifts γ (p1utE h x 0) hγ
      exact ⟨Γ, h2, by rw [h1]; rfl⟩)
    (fun γ γ' Γ Γ' h1 h1' h2 h2' h3 h3' h4 => by
      have h5 : ∀ t, (Γ t).1 = γ t := fun t => congrFun h3 t
      have h5' : ∀ t, (Γ' t).1 = γ' t := fun t => congrFun h3' t
      refine p1ut_ext h ((h5 1).trans (h4.trans (h5' 1).symm)) ?_
      have e1 := p1ut_inc_eq h (⟨γ, h1, rfl⟩ : Path x (γ 1))
        (p1ut_lift_of_cont h Γ.continuous (φ := γ) h3)
      have e2 := p1ut_inc_eq h (⟨γ', h1', h4.symm⟩ : Path x (γ 1))
        (p1ut_lift_of_cont h Γ'.continuous (φ := γ') h3')
      have e3 := e1.symm.trans ((key _ _).trans e2)
      rw [h2, h2'] at e3
      linarith)
  exact ⟨fun z => p1utV h (Γ z), p1ut_lift_of_cont h Γ.continuous hΓ⟩

end Per

end GWMemoir
