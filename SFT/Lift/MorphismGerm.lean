import SFT.Lift.ModelDeco
import SFT.Lift.LocallyConstant
import SFT.Perturbation.EndBlindAlong
import SFT.Perturbation.DiscFieldChart

/-!
# The morphisms near a morphism, read in charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 15 and 17; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 7.1.4 and 12.5.1.

`a` is a representative of the Cauchy–Riemann section, `σ : x → x'` a morphism of its ep-groupoid, `T`, `T'` trivializations near `x` and `x'` by charts at buildings. Each morphism `φ` near `σ` belongs to one
isomorphism of the buildings over `s(φ)` and `t(φ)` (`ChartTriv.morIso`). These isomorphisms form a core-smooth germ of transitions between the two charts.

* `ChartData.transOf`: the transition `(p, f, p')` of an isomorphism `f`.
* **`ChartTriv.exists_morGerm`**: there is a core-smooth germ `Φ` with `Φ(ψ(s φ)) = (ψ(s φ), morIso φ, ψ'(t φ))` for all `φ` near `σ`.
* **`ModelDeco.eventually_act_loc`**: `φ_*(T_y d) = T'_{y'}(σ_* d)` for all `φ : y → y'` near `σ`. **`ModelDeco.eventually_loc_eq`**: the local choices of the decorations for two trivializations with the same value at
  `x` agree near `x`.
* `Perturbation.Change.exists_smoothGerm`: the map `f` of the transition between two charts, with its isomorphisms, is a core-smooth germ.
* **`ChartTriv.eventually_change`**: `ψ'(t φ) = f(ψ(s φ))` for all `φ` near `σ`, where `f` is the map of any data `Change` over the isomorphism of `σ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold Polyfold.SBLocalization ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The transition of an isomorphism -/

namespace ChartData

variable {X X' : ChartData δ} {hX : X.IsFull} {hX' : X'.IsFull}

/-- **The transition `(p, f, p')`** of an isomorphism `f : Ψ(p) → Ψ'(p')`. -/
def transOf (hX : X.IsFull) (hX' : X'.IsFull) (p : X.Space) (p' : X'.Space) (f : Building.Iso (glued p.down.1 p.down.2) (glued p'.down.1 p'.down.2)) : (X.uniformizer hX).Trans (X'.uniformizer hX') :=
  ⟨p, (⟨_, _, f⟩, name p.down.1, name p'.down.1), p', rfl, rfl⟩

variable {p : X.Space} {p' : X'.Space} {f : Building.Iso (glued p.down.1 p.down.2) (glued p'.down.1 p'.down.2)}

theorem trSrc_transOf : trSrc (transOf hX hX' p p' f) = p := rfl

theorem trTgt_transOf : trTgt (transOf hX hX' p p' f) = p' := rfl

theorem trIso_transOf : trIso (transOf hX hX' p p' f) = f := rfl

/-- Every transition is of this form. -/
theorem exists_eq_transOf {b : (X.uniformizer hX).Trans (X'.uniformizer hX')} (h1 : trSrc b = p) (h2 : trTgt b = p') : ∃ f, b = transOf hX hX' p p' f := by
  subst h1 h2
  exact ⟨trIso b, trans_ext rfl rfl fun _ _ _ h => h⟩

end ChartData

/-! ## 2. The germ of the morphisms near `σ` -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- A transition between two charts with given end points, and its action on the forms. -/
theorem exists_transOf_forms (i j : CRChart δ 𝒞) {b : (i.X.uniformizer i.full).Trans (j.X.uniformizer j.full)} {p : i.X.Space} {p' : j.X.Space} (h1 : trSrc b = p) (h2 : trTgt b = p') :
    ∃ f, b = transOf i.full j.full p p' f ∧ ∀ (k : i.D.Total) (k' : j.D.Total) (hk : i.D.proj k = trSrc b) (hk' : j.D.proj k' = trTgt b) (e : i.D.proj k = p) (e' : j.D.proj k' = p'),
      j.D.toForms (trTgt b) ⟨k', hk'⟩ = (trIso b).act 0 (i.D.toForms (trSrc b) ⟨k, hk⟩) → j.D.toForms p' ⟨k', e'⟩ = f.act 0 (i.D.toForms p ⟨k, e⟩) := by
  subst h1 h2
  exact ⟨trIso b, trans_ext rfl rfl fun _ _ _ h => h, fun _ _ _ _ _ _ h => h⟩

namespace ChartTriv

/-- Two trivializations near `x` differ by a core-smooth germ of transitions `(ψ(y), f_y, ψ'(y))`, where `f_y` carries the forms of `w` to those of `w`. -/
theorem exists_germ_src {x : a.S.A.Obj} (U T' : ChartTriv a x) : ∃ (S : Set U.i.X.Space) (Φ : U.i.X.Space → (U.i.X.uniformizer U.i.full).Trans (T'.i.X.uniformizer T'.i.full)), IsOpen S ∧ U.ψ x ∈ S ∧
    (∀ p ∈ S, trSrc (Φ p) = p) ∧ IsSmoothGerm U.i.full T'.i.full Φ S ∧ ∀ᶠ y in 𝓝 x, ∃ f, Φ (U.ψ y) = transOf U.i.full T'.i.full (U.ψ y) (T'.ψ y) f ∧
      ∀ w, a.S.A.P w = y → ∀ (h : U.i.D.proj (U.Φ w) = U.ψ y) (h' : T'.i.D.proj (T'.Φ w) = T'.ψ y), T'.i.D.toForms (T'.ψ y) ⟨T'.Φ w, h'⟩ = f.act 0 (U.i.D.toForms (U.ψ y) ⟨U.Φ w, h⟩) := by
  obtain ⟨S, Φ, -, hS, hxS, hΦ, -, -, -, hev⟩ := exists_germ U T'
  -- the points of the chart near `ψ(x)` come from objects near `x`
  have h1 := U.iso.base
  have h2 : ContinuousAt U.ψinv (U.ψ x) := h1.isScSmoothOn_inv.continuousOn.continuousAt (h1.isOpen_target.mem_nhds (h1.mapsTo U.mem))
  have h3 : U.ψinv (U.ψ x) = x := h1.left_inv _ U.mem
  rw [ContinuousAt, h3] at h2
  have hopen : ∀ᶠ p in 𝓝 (U.ψ x), trSrc (Φ p) = p := by
    filter_upwards [h2.eventually hev, h1.isOpen_target.mem_nhds (h1.mapsTo U.mem)] with p hp hp'
    have h5 : U.ψ (U.ψinv p) = p := h1.right_inv _ hp'
    have h6 := hp.2.2.2.1
    rwa [h5] at h6
  obtain ⟨S₁, k1, k2, k3⟩ := _root_.mem_nhds_iff.1 hopen
  refine ⟨S ∩ S₁, Φ, hS.inter k2, ⟨hxS, k3⟩, fun p hp => k1 hp.2, fun x₀ hx₀ => ?_, hev.mono fun y hy => ?_⟩
  · obtain ⟨N, n1, n2, ⟨f, f1, f2⟩, P, i1, i2, i3, θ, t1, t2⟩ := hΦ x₀ hx₀.1
    exact ⟨N, n1, n2, ⟨f, f1, fun x hx => f2 x hx.1⟩, P, i1, i2, i3, θ, t1, fun x hx => t2 x hx.1⟩
  · obtain ⟨-, -, -, b1, b2, b3⟩ := hy
    obtain ⟨f, hf, hw⟩ := exists_transOf_forms U.i T'.i b1 b2
    exact ⟨f, hf, fun w hwy h h' => hw _ _ (h.trans b1.symm) (h'.trans b2.symm) h h' (b3 ⟨w, hwy⟩ _ _)⟩

/-- The same, for the data of the trivializations. -/
theorem exists_germ_data {x : a.S.A.Obj} {i : CRChart δ 𝒞} {ψ : a.S.A.Obj → i.X.Space} {ψinv : i.X.Space → a.S.A.Obj} {Φ₀ : a.S.A.W → i.D.Total} {Φinv : i.D.Total → a.S.A.W} {V : Set a.S.A.Obj} {V' : Set i.X.Space}
    (iso : a.S.A.B.IsLocalIso₂ i.D.bundle ψ ψinv Φ₀ Φinv V V') (mem : x ∈ V)
    (orbit : ∀ w, a.S.A.P w ∈ V → a.S.Γ (a.S.A.E.toEpGroupoid.π w) = (formsFunctor δ).groupoid.π ((i.bundleChart 𝒬).obj (show (i.bundleChart 𝒬).K from Φ₀ w)))
    {i' : CRChart δ 𝒞} {ψ' : a.S.A.Obj → i'.X.Space} {ψinv' : i'.X.Space → a.S.A.Obj} {Φ₀' : a.S.A.W → i'.D.Total} {Φinv' : i'.D.Total → a.S.A.W} {V₁ : Set a.S.A.Obj} {V₁' : Set i'.X.Space}
    (iso' : a.S.A.B.IsLocalIso₂ i'.D.bundle ψ' ψinv' Φ₀' Φinv' V₁ V₁') (mem' : x ∈ V₁)
    (orbit' : ∀ w, a.S.A.P w ∈ V₁ → a.S.Γ (a.S.A.E.toEpGroupoid.π w) = (formsFunctor δ).groupoid.π ((i'.bundleChart 𝒬).obj (show (i'.bundleChart 𝒬).K from Φ₀' w))) :
    ∃ (S : Set i.X.Space) (Φ : i.X.Space → (i.X.uniformizer i.full).Trans (i'.X.uniformizer i'.full)), IsOpen S ∧ ψ x ∈ S ∧
    (∀ p ∈ S, trSrc (Φ p) = p) ∧ IsSmoothGerm i.full i'.full Φ S ∧ ∀ᶠ y in 𝓝 x, ∃ f, Φ (ψ y) = transOf i.full i'.full (ψ y) (ψ' y) f ∧
      ∀ w, a.S.A.P w = y → ∀ (h : i.D.proj (Φ₀ w) = ψ y) (h' : i'.D.proj (Φ₀' w) = ψ' y), i'.D.toForms (ψ' y) ⟨Φ₀' w, h'⟩ = f.act 0 (i.D.toForms (ψ y) ⟨Φ₀ w, h⟩) :=
  exists_germ_src ⟨i, ψ, ψinv, Φ₀, Φinv, V, V', iso, mem, orbit⟩ ⟨i', ψ', ψinv', Φ₀', Φinv', V₁, V₁', iso', mem', orbit'⟩

set_option maxHeartbeats 800000 in
-- The data of the carried trivialization are unfolded.
/-- The germ for the trivialization carried along `σ`. -/
theorem exists_germ_along {x₀ x₀' : a.S.A.Obj} {σ : a.S.A.Mor} (T : ChartTriv a x₀) (T' : ChartTriv a x₀') (hx : a.S.A.X.src σ ∈ T.V) (hx' : a.S.A.X.tgt σ ∈ T'.V) :
    ∃ (S : Set T.i.X.Space) (Φ : T.i.X.Space → (T.i.X.uniformizer T.i.full).Trans (T'.i.X.uniformizer T'.i.full)), IsOpen S ∧ T.ψ ((a.S.A.E.morIso σ).ϕ (a.S.A.X.tgt σ)) ∈ S ∧
    (∀ p ∈ S, trSrc (Φ p) = p) ∧ IsSmoothGerm T.i.full T'.i.full Φ S ∧ ∀ᶠ y in 𝓝 (a.S.A.X.tgt σ), ∃ f, Φ (T.ψ ((a.S.A.E.morIso σ).ϕ y)) = transOf T.i.full T'.i.full (T.ψ ((a.S.A.E.morIso σ).ϕ y)) (T'.ψ y) f ∧
      ∀ w, a.S.A.P w = y → ∀ (h : T.i.D.proj (T.Φ ((a.S.A.E.morIso σ).Φ w)) = T.ψ ((a.S.A.E.morIso σ).ϕ y)) (h' : T'.i.D.proj (T'.Φ w) = T'.ψ y),
        T'.i.D.toForms (T'.ψ y) ⟨T'.Φ w, h'⟩ = f.act 0 (T.i.D.toForms (T.ψ ((a.S.A.E.morIso σ).ϕ y)) ⟨T.Φ ((a.S.A.E.morIso σ).Φ w), h⟩) :=
  exists_germ_data (i := T.i) (ψ := fun y => T.ψ ((a.S.A.E.morIso σ).ϕ y)) (Φ₀ := fun w => T.Φ ((a.S.A.E.morIso σ).Φ w)) ((T.recentre hx).along σ).iso ((T.recentre hx).along σ).mem ((T.recentre hx).along σ).orbit T'.iso hx' T'.orbit

/-- The image of `μ(φ, w)` in the carried trivialization is that of `w`, for `φ` in the sheet of `σ`. -/
theorem along_Φ_μ {x₀ : a.S.A.Obj} {σ : a.S.A.Mor} (T : ChartTriv a x₀) {φ : a.S.A.Mor} (hc : φ ∈ (a.S.A.X.sheetAt σ).carrier) {w : a.S.A.W} (h : a.S.A.P w = a.S.A.X.src φ) :
    T.Φ ((a.S.A.E.morIso σ).Φ (a.S.A.E.μ ⟨(φ, w), h⟩)) = T.Φ w := by
  have h4 : a.S.A.E.μ ⟨(φ, w), h⟩ = (a.S.A.E.morIso σ).Ψ w := by
    have h5 : (a.S.A.X.sheetAt σ).srcInv (a.S.A.P w) = φ := (congrArg _ h).trans ((a.S.A.X.sheetAt σ).isScDiffeoOn_src.left_inv _ hc)
    have h6 : a.S.A.P w = a.S.A.X.src ((a.S.A.X.sheetAt σ).srcInv (a.S.A.P w)) := by rw [h5]; exact h
    exact ((a.S.A.E.sectionAct_of_eq _ h6).trans (a.S.A.E.μ_congr (q' := ⟨(φ, w), h⟩) (Prod.ext h5 rfl))).symm
  rw [h4]
  refine congrArg T.Φ ((a.S.A.E.morIso σ).zero.right_inv _ ?_)
  change a.S.A.P w ∈ (a.S.A.X.sheetAt σ).srcSet
  rw [h]; exact (a.S.A.X.sheetAt σ).isScDiffeoOn_src.mapsTo hc

/-- An isomorphism with the action `μ(φ, ·)` on the forms is that of `φ`. -/
theorem eq_morIso_of_forms {x₀ x₀' : a.S.A.Obj} {T : ChartTriv a x₀} {T' : ChartTriv a x₀'} {φ : a.S.A.Mor} (hy : a.S.A.X.src φ ∈ T.V) (hy' : a.S.A.X.tgt φ ∈ T'.V) (f : (T.bld (a.S.A.X.src φ)).Iso (T'.bld (a.S.A.X.tgt φ)))
    (h3 : ∀ (w : a.S.A.W) (h : a.S.A.P w = a.S.A.X.src φ) (h' : T.i.D.proj (T.Φ w) = T.ψ (a.S.A.X.src φ)) (hw : T'.i.D.proj (T'.Φ (a.S.A.E.μ ⟨(φ, w), h⟩)) = T'.ψ (a.S.A.X.tgt φ)),
      T'.i.D.toForms (T'.ψ (a.S.A.X.tgt φ)) ⟨T'.Φ (a.S.A.E.μ ⟨(φ, w), h⟩), hw⟩ = f.act 0 (T.i.D.toForms (T.ψ (a.S.A.X.src φ)) ⟨T.Φ w, h'⟩)) :
    f = morIso (T := T) (T' := T') φ rfl rfl hy hy' := by
  refine IsMorIso.eq_morIso (h1 := rfl) (h2 := rfl) (hy := hy) (hy' := hy') fun w h h1 h2 => ?_
  have g1 : T.i.D.proj (T.Φ w) = T.ψ (a.S.A.X.src φ) := (T.iso.covers (by rw [h]; exact hy)).trans (congrArg T.ψ h)
  have g2 : T'.i.D.proj (T'.Φ (a.S.A.E.μ ⟨(φ, w), h⟩)) = T'.ψ (a.S.A.X.tgt φ) := (T'.iso.covers (by rw [h2]; exact hy')).trans (congrArg T'.ψ h2)
  have k1 : T.form (a.S.A.X.src φ) ⟨w, h1⟩ = T.i.D.toForms (T.ψ (a.S.A.X.src φ)) ⟨T.Φ w, g1⟩ := T.form_apply hy ⟨w, h1⟩ g1
  have k2 : T'.form (a.S.A.X.tgt φ) ⟨a.S.A.E.μ ⟨(φ, w), h⟩, h2⟩ = T'.i.D.toForms (T'.ψ (a.S.A.X.tgt φ)) ⟨T'.Φ (a.S.A.E.μ ⟨(φ, w), h⟩), g2⟩ := T'.form_apply hy' ⟨_, h2⟩ g2
  have k3 := (h3 w h g1 g2).symm
  exact (congrArg (f.act 0) k1).trans (k3.trans k2.symm)

/-- **The morphisms near `σ` form a core-smooth germ of transitions** in two trivializations near the source and the target of `σ`. -/
theorem exists_morGerm {x₀ x₀' : a.S.A.Obj} {σ : a.S.A.Mor} (T : ChartTriv a x₀) (T' : ChartTriv a x₀') (hx : a.S.A.X.src σ ∈ T.V) (hx' : a.S.A.X.tgt σ ∈ T'.V) :
    ∃ (S : Set T.i.X.Space) (Φ : T.i.X.Space → (T.i.X.uniformizer T.i.full).Trans (T'.i.X.uniformizer T'.i.full)), IsOpen S ∧ T.ψ (a.S.A.X.src σ) ∈ S ∧ (∀ p ∈ S, trSrc (Φ p) = p) ∧ IsSmoothGerm T.i.full T'.i.full Φ S ∧
      ∀ᶠ φ in 𝓝 σ, ∀ (hy : a.S.A.X.src φ ∈ T.V) (hy' : a.S.A.X.tgt φ ∈ T'.V), Φ (T.ψ (a.S.A.X.src φ)) = transOf T.i.full T'.i.full (T.ψ (a.S.A.X.src φ)) (T'.ψ (a.S.A.X.tgt φ)) (morIso (T := T) (T' := T') φ rfl rfl hy hy') := by
  obtain ⟨S, Φ, hS, hxS, hs, hΦ, hev⟩ := exists_germ_along T T' hx hx'
  refine ⟨S, Φ, hS, congrArg T.ψ (a.S.A.E.morIso_ϕ_tgt σ) ▸ hxS, hs, hΦ, ?_⟩
  filter_upwards [a.S.A.X.continuous_tgt.continuousAt.eventually hev, (a.S.A.X.sheetAt σ).isScDiffeoOn_tgt.isOpen_source.mem_nhds (a.S.A.X.mem_sheetAt σ)] with φ hφ hc hy hy'
  have e2 : (a.S.A.E.morIso σ).ϕ (a.S.A.X.tgt φ) = a.S.A.X.src φ := congrArg a.S.A.X.src ((a.S.A.X.sheetAt σ).isScDiffeoOn_tgt.left_inv _ hc)
  have key : ∀ z, z = a.S.A.X.src φ → (∃ f, Φ (T.ψ z) = transOf T.i.full T'.i.full (T.ψ z) (T'.ψ (a.S.A.X.tgt φ)) f ∧ ∀ w, a.S.A.P w = a.S.A.X.tgt φ → ∀ (h : T.i.D.proj (T.Φ ((a.S.A.E.morIso σ).Φ w)) = T.ψ z)
      (h' : T'.i.D.proj (T'.Φ w) = T'.ψ (a.S.A.X.tgt φ)), T'.i.D.toForms (T'.ψ (a.S.A.X.tgt φ)) ⟨T'.Φ w, h'⟩ = f.act 0 (T.i.D.toForms (T.ψ z) ⟨T.Φ ((a.S.A.E.morIso σ).Φ w), h⟩)) →
      Φ (T.ψ (a.S.A.X.src φ)) = transOf T.i.full T'.i.full (T.ψ (a.S.A.X.src φ)) (T'.ψ (a.S.A.X.tgt φ)) (morIso (T := T) (T' := T') φ rfl rfl hy hy') := by
    rintro _ rfl ⟨f, hf, hw⟩
    refine hf.trans (congrArg _ (eq_morIso_of_forms hy hy' f fun w h h' h'' => ?_))
    have h3 := T.along_Φ_μ hc h
    refine (hw _ (a.S.A.E.P_μ _) (h3 ▸ h') h'').trans ?_
    exact congrArg (f.act 0) (congrArg (T.i.D.toForms (T.ψ (a.S.A.X.src φ))) (Subtype.ext h3))
  exact key _ e2 hφ

end ChartTriv

/-! ## 3. The decorations -/

namespace ModelDeco

variable {bp : orbits H → Q} {x₀ x₀' x x' : a.S.A.Obj}

/-- **The local choices of the decorations are compatible with the morphisms**: `φ_*(T_y d) = T'_{y'}(σ_* d)` for all morphisms `φ : y → y'` near `σ : x → x'`. -/
theorem eventually_act_loc {σ : a.S.A.Mor} (h1 : a.S.A.X.src σ = x) (h2 : a.S.A.X.tgt σ = x') (T : ChartTriv a x₀) (T' : ChartTriv a x₀') (hx : x ∈ T.V) (hx' : x' ∈ T'.V) (d : ModelDeco a bp x) :
    ∀ᶠ φ in 𝓝 σ, ∀ (y y' : a.S.A.Obj) (e : a.S.A.X.src φ = y) (e' : a.S.A.X.tgt φ = y') (hy : y ∈ T.V) (hy' : y' ∈ T'.V), act bp φ e e' (loc T hx d hy) = loc T' hx' (act bp σ h1 h2 d) hy' := by
  subst h1 h2
  obtain ⟨S, Φ, hS, hxS, hs, hΦ, hev⟩ := ChartTriv.exists_morGerm T T' hx hx'
  let D := (transport bp (T.pt (a.S.A.X.src σ)).2).symm (inTriv T hx d)
  let D' := (transport bp (T'.pt (a.S.A.X.tgt σ)).2).symm (ChartTriv.decoIso (T := T) (T' := T') bp σ rfl rfl hx hx' (inTriv T hx d))
  have h0 : Carries (trIso (Φ (T.ψ (a.S.A.X.src σ)))) D D' := by
    rw [hev.self_of_nhds hx hx']
    change DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt (ChartTriv.morIso (T := T) (T' := T') σ rfl rfl hx hx') (transport bp (T.pt (a.S.A.X.src σ)).2 D) = transport bp (T'.pt (a.S.A.X.tgt σ)).2 D'
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  have h3 := hΦ.eventually_transport hS hs hxS h0
  have hc : ContinuousAt (fun φ => T.ψ (a.S.A.X.src φ)) σ :=
    (T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds hx)).comp (f := a.S.A.X.src) a.S.A.X.continuous_src.continuousAt
  filter_upwards [hc.eventually h3, hev] with φ b1 b2 y y' e e' hy hy'
  subst e e'
  rw [b2 hy hy'] at b1
  have b3 : DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt (ChartTriv.morIso (T := T) (T' := T') φ rfl rfl hy hy') (transport bp (T.pt (a.S.A.X.src φ)).2 D) = transport bp (T'.pt (a.S.A.X.tgt φ)).2 D' := b1
  apply (inTriv T' hy').injective
  rw [inTriv_act rfl rfl T T' hy hy', loc, loc, Equiv.apply_symm_apply, Equiv.apply_symm_apply, inTriv_act rfl rfl T T' hx hx']
  exact b3

/-- **The local choices in two trivializations agree near `x`** if they agree at `x`. -/
theorem eventually_loc_eq (T : ChartTriv a x₀) (T' : ChartTriv a x₀') (hx : x ∈ T.V) (hx' : x ∈ T'.V) (d : ModelDeco a bp x) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ T.V) (hy' : y ∈ T'.V), loc T hx d hy = loc T' hx' d hy' := by
  have h := a.S.A.X.continuous_unit.continuousAt.eventually (eventually_act_loc (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) T T' hx hx' d)
  filter_upwards [h] with y hy h1 h2
  have h3 := hy y y (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) h1 h2
  rwa [act_unit, act_unit] at h3

end ModelDeco

/-! ## 4. The map of the transition -/

namespace Perturbation.Change

attribute [local instance] marksFintype

variable {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')}

/-- The isomorphism over the centre is `Φ₀`. -/
theorem transOf_center (C : Change X X' hp' Φ₀) (hX : X.IsFull) (hX' : X'.IsFull) (hU : X.center ∈ C.M.U) (hf : C.f X.center ∈ X'.O) (Ψ : Building.Iso (glued X.center X.center_mem) (glued (C.f X.center) hf))
    (hΨ : ∀ c y q, Ψ.φ.φ (X.pr X.center ⟨c, y⟩) = X'.pr (C.f X.center) ⟨C.D.e c, q⟩ ↔
      (C.D.g c).inv (C.D.tau X'.K (X.center, C.M.x X.center) c) (C.M.tgtPr X.center c q) = (X.𝓕.S.G c).𝒟.proj (X.𝓕.T.plumb (X.𝓕.parO X.center) c) y) :
    transOf hX hX' ⟨⟨X.center, X.center_mem⟩⟩ ⟨⟨C.f X.center, hf⟩⟩ Ψ = transOf hX hX' ⟨⟨X.center, X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀ := by
  have h0 : ∀ y y', Φ₀.φ.φ (X.pr X.center y) = X'.pr p₀' y' → Ψ.φ.φ (X.pr X.center y) = X'.pr (C.f X.center) y' := by
    intro y y' h1
    obtain ⟨y₁, hy₁, h2⟩ := exists_pr p₀' (X'.pr p₀' y')
    have key : ∀ {r r' : X'.Sp 0} (_ : r' = r) {z z'}, X'.pr r z = X'.pr r z' → X'.pr r' z = X'.pr r' z' := by rintro r _ rfl z z' h; exact h
    refine Eq.trans ?_ (key C.f_center h2)
    have h3 : Φ₀.φ.φ (X.pr X.center y) = X'.pr p₀' y₁ := h1.trans h2.symm
    obtain ⟨c, y⟩ := y
    obtain ⟨c', y₁⟩ := y₁
    have h4 := (C.start _ _ _ _).1 h3
    obtain rfl : C.D.e c = c' := congrArg Sigma.fst ((C.D.eq c _).symm.trans h4)
    refine (hΨ c y y₁).2 ?_
    have h5 := C.M.start_apply (goodAt X.center_mem).param c ((BuildingFamily.mem_dom_iff_member (.of_mem (mem_glueDom hp')) (goodAt hp').param).1 hy₁) h4
    exact (congrArg _ h5).symm.trans ((PtGerm.inv_apply (C.D.g c) (C.M.germ X.center hU _ (C.M.mem_V X.center hU) c)).1 _)
  exact (trans_ext (b := transOf hX hX' ⟨⟨X.center, X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀) (b' := transOf hX hX' ⟨⟨X.center, X.center_mem⟩⟩ ⟨⟨C.f X.center, hf⟩⟩ Ψ) rfl (ULift.ext _ _ (Subtype.ext C.f_center.symm)) fun y _ y' h1 => h0 y y' h1).symm

/-- **The map `f` with its isomorphisms is a core-smooth germ** through `Φ₀`. -/
theorem exists_smoothGerm (C : Change X X' hp' Φ₀) (hX : X.IsFull) (hX' : X'.IsFull) :
    ∃ (S : Set X.Space) (Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')), IsOpen S ∧ (⟨⟨X.center, X.center_mem⟩⟩ : X.Space) ∈ S ∧
      Φ ⟨⟨X.center, X.center_mem⟩⟩ = transOf hX hX' ⟨⟨X.center, X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀ ∧ (∀ p ∈ S, trSrc (Φ p) = p) ∧ IsSmoothGerm hX hX' Φ S ∧ ∀ p ∈ S, (trTgt (Φ p)).down.1 = C.f p.down.1 := by
  classical
  obtain ⟨N, n1, n2, n3, n4⟩ := C.tr.exists_iso X.hβ C.Θ_emb (mem_glueDom X.center_mem)
  have n5 : ∀ p : ↥(X.O ∩ N), ∃ (hq : C.f p.1 ∈ X'.O) (Ψ : Building.Iso (glued p.1 p.2.1) (glued (C.f p.1) hq)), ∀ c y q, Ψ.φ.φ (X.pr p.1 ⟨c, y⟩) = X'.pr (C.f p.1) ⟨C.D.e c, q⟩ ↔
      (C.D.g c).inv (C.D.tau X'.K (p.1, C.M.x p.1) c) (C.M.tgtPr p.1 c q) = (X.𝓕.S.G c).𝒟.proj (X.𝓕.T.plumb (X.𝓕.parO p.1) c) y := fun p =>
    n4 p.1 p.2.2 (r_nonneg p.2.1) (isBuilding p.2.1) (mem_range p.2.1)
  choose hf Ψ hΨ using n5
  have hNU : N ⊆ C.M.U := n3.trans (C.tr.sub.trans C.T.sub)
  let z₀ : X.Space := ⟨⟨X.center, X.center_mem⟩⟩
  let S : Set X.Space := {x | x.down.1 ∈ N}
  have hS : IsOpen S := n1.preimage X.isInducing_val.continuous
  let b : ∀ x ∈ S, (X.uniformizer hX).Trans (X'.uniformizer hX') := fun x hx => transOf hX hX' x ⟨⟨C.f x.down.1, hf ⟨_, x.down.2, hx⟩⟩⟩ (Ψ ⟨_, x.down.2, hx⟩)
  let Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX') := fun x => if hx : x ∈ S then b x hx else transOf hX hX' z₀ ⟨⟨p₀', hp'⟩⟩ Φ₀
  have hΦ : ∀ x (hx : x ∈ S), Φ x = b x hx := fun x hx => dif_pos hx
  have hsrc : ∀ x ∈ S, trSrc (Φ x) = x := fun x hx => by rw [hΦ x hx]; rfl
  have htgt : ∀ x ∈ S, (trTgt (Φ x)).down.1 = C.f x.down.1 := fun x hx => by rw [hΦ x hx]; rfl
  refine ⟨S, Φ, hS, n2, ?_, hsrc, fun x₀ hx₀ => ?_, htgt⟩
  · -- the value at the centre
    exact (hΦ z₀ n2).trans (transOf_center C hX hX' (hNU n2) _ _ (hΨ ⟨_, X.center_mem, n2⟩))
  · -- the regularity
    refine ⟨N, n1, hx₀, ⟨C.f, C.tr.smooth.of_subset (isScDomain_quad n1) (inter_subset_inter_left _ n3), fun x hx _ => htgt x hx⟩, ∀ c, C.D.WSp c, inferInstance, inferInstance, inferInstance, C.M.theta,
      C.M.isScSmooth_theta.of_subset (isScDomain_quad n1) (inter_subset_left.trans hNU), fun x hx _ => ?_⟩
    have hr : ContinuousAt (fun z : X.Space => (trSrc (Φ z)).down.1) x := X.isInducing_val.continuous.continuousAt.congr ((hS.eventually_mem hx).mono fun z hz => (congrArg (fun w : X.Space => w.down.1) (hsrc z hz)).symm)
    refine (smoothFamilyAt_theta C.M (r := fun z : X.Space => (trSrc (Φ z)).down.1) (p' := fun z => (trTgt (Φ z)).down.1) (R := fun z => trRel (Φ z)) hr ?_ ?_ ?_).congr_param ((hS.eventually_mem hx).mono fun z hz => ?_)
    · rw [hsrc x hx]; exact hNU hx
    · filter_upwards [hS.eventually_mem hx] with z hz
      rw [hsrc z hz, htgt z hz]; exact C.tr.par_eq z.down.1 (n3 hz) (r_nonneg z.down.2)
    · filter_upwards [hS.eventually_mem hx] with z hz
      rw [hΦ z hz]
      exact fun c y q h => (hΨ ⟨_, z.down.2, hz⟩ c y q).2 h
    · rw [hsrc z hz]

end Perturbation.Change

namespace ChartTriv

variable {σ : a.S.A.Mor} {T : ChartTriv a (a.S.A.X.src σ)} {T' : ChartTriv a (a.S.A.X.tgt σ)}

/-- **The data of the transition over `σ`**, if `T` is centred at `s(σ)`. -/
theorem exists_change (h : T.ψ (a.S.A.X.src σ) = ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩) :
    ∃ (Φ₀ : Building.Iso (T.i.X.glued T.i.X.center T.i.X.center_mem) (T'.i.X.glued (T'.pt (a.S.A.X.tgt σ)).1 (T'.pt (a.S.A.X.tgt σ)).2)) (_ : Perturbation.Change T.i.X T'.i.X (T'.pt (a.S.A.X.tgt σ)).2 Φ₀),
      transOf T.i.full T'.i.full (T.ψ (a.S.A.X.src σ)) (T'.ψ (a.S.A.X.tgt σ)) (morIso σ rfl rfl T.mem T'.mem) = transOf T.i.full T'.i.full ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ (T'.ψ (a.S.A.X.tgt σ)) Φ₀ := by
  obtain ⟨Φ₀, h1⟩ := exists_eq_transOf (b := transOf T.i.full T'.i.full (T.ψ (a.S.A.X.src σ)) (T'.ψ (a.S.A.X.tgt σ)) (morIso σ rfl rfl T.mem T'.mem)) (p := ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩) (p' := T'.ψ (a.S.A.X.tgt σ)) h rfl
  exact ⟨Φ₀, (Perturbation.Change.nonempty (X := T.i.X) (X' := T'.i.X) (T'.pt (a.S.A.X.tgt σ)).2 Φ₀).some, h1⟩

/-- **The transition of the ep-groupoid in charts is the map `f`**: `ψ'(t φ) = f(ψ(s φ))` for all morphisms `φ` near `σ`, for all data over the isomorphism of `σ`. -/
theorem eventually_change {p₀' : T'.i.X.Sp 0} {hp' : p₀' ∈ T'.i.X.O} {Φ₀ : Building.Iso (T.i.X.glued T.i.X.center T.i.X.center_mem) (T'.i.X.glued p₀' hp')} (C : Perturbation.Change T.i.X T'.i.X hp' Φ₀)
    (h : transOf T.i.full T'.i.full (T.ψ (a.S.A.X.src σ)) (T'.ψ (a.S.A.X.tgt σ)) (morIso σ rfl rfl T.mem T'.mem) = transOf T.i.full T'.i.full ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀) :
    ∀ᶠ φ in 𝓝 σ, (T'.pt (a.S.A.X.tgt φ)).1 = C.f (T.pt (a.S.A.X.src φ)).1 := by
  obtain ⟨S, Φ, hS, hxS, hs, hΦ, hev⟩ := exists_morGerm T T' T.mem T'.mem
  obtain ⟨S₁, Φ₁, hS₁, hxS₁, h0, hs₁, hΦ₁, hf⟩ := C.exists_smoothGerm T.i.full T'.i.full
  have e0 : T.ψ (a.S.A.X.src σ) = ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ := congrArg trSrc h
  have e1 : Φ (T.ψ (a.S.A.X.src σ)) = Φ₁ (T.ψ (a.S.A.X.src σ)) := by
    rw [hev.self_of_nhds T.mem T'.mem, h, e0, h0]
  rw [← e0] at hxS₁
  have h2 := (hΦ.eventually_eq hΦ₁ hS hS₁ hs hs₁ hxS hxS₁ e1).and (hS₁.eventually_mem hxS₁)
  have hc : ContinuousAt (fun φ => T.ψ (a.S.A.X.src φ)) σ :=
    (T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds T.mem)).comp (f := a.S.A.X.src) a.S.A.X.continuous_src.continuousAt
  filter_upwards [hc.eventually h2, hev, a.S.A.X.continuous_src.continuousAt.eventually (T.iso.base.isOpen_source.eventually_mem T.mem), a.S.A.X.continuous_tgt.continuousAt.eventually (T'.iso.base.isOpen_source.eventually_mem T'.mem)] with φ b1 b2 b3 b4
  have b5 := hf _ b1.2
  rw [← b1.1, b2 b3 b4] at b5
  exact b5

end ChartTriv

end SFT
