import SFT.Filler.SectionFields

/-!
# The coordinates of the space of maps by sections along a smooth building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 8.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.9 and Theorem 3.20.

`v₀ = (n₀, h₀)` is a building of all classes `ũ₀ = (a, u)` as an element of the space of maps `Z`, `e_y` are the maps of `SectionChart` along it, and `E_n` is the field of `ParField`.

* `SecSp`: the sc-Banach space `ℝ^{…} ⊕ sec` of the parameters `n` and the sections `h` of `ũ₀^* T(ℝ × Q)`.
* **`SecMap`**, **`exists_secMap`**: the map `Θ(n, h)(y) = e_y(E_n(y) + h(y))` is sc-smooth from `{n ∈ O}` into `Z`; there is an sc-smooth map `Θ⁻` on `{v = (n, h) ∈ Z, n ∈ O}` with `Θ⁻ Θ = id` for small sections and
  `Θ Θ⁻ v = v` for the maps `v` near `v₀` with values in `ℝ × Q`.
* **`SecMap.eventually_left`**, **`eventually_right`**, `mem_range`: the statements in neighbourhoods of `(n₀, 0)` and `v₀`, and the values of `Θ` in `ℝ × Q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

local notation "β₀" => Real.smoothTransition
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}

/-! ## 1. Elements which are smooth on all levels -/

/-- A constant map with a smooth value is sc-smooth. -/
theorem isScSmooth_const' {G H : ScBanach} {V : Set (G 0)} (hV : IsScDomain G V) {k : H 0} (hk : k ∈ H.smooth) : IsScSmooth (E := G) (F := H) V fun _ => k := by
  refine IsScSmooth.of_contDiffOn_levels hV (fun m _ _ => H.mem_smooth_iff.1 hk m) fun m => ?_
  obtain ⟨y, hy⟩ := H.mem_smooth_iff.1 hk m
  have : ∀ z ∈ G.lvlSet V m, levelMap (E := G) (F := H) (fun _ => k) m z = y := fun z _ => levelMap_eq_of_toBase_eq hy
  exact contDiffOn_const.congr this

lemma op_mem_smooth {G H : ScBanach} (T : ScOperator G H) {k : G 0} (hk : k ∈ G.smooth) : T 0 k ∈ H.smooth := by
  refine H.mem_smooth_iff.2 fun m => ?_
  obtain ⟨y, hy⟩ := G.mem_smooth_iff.1 hk m
  exact ⟨T m y, by rw [ScOperator.toBase_comm, hy]⟩

/-- Maps of all levels are smooth points. -/
theorem exists_smooth_ev {X : NodedSurface} {W : EndSystem X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {f : X.S → V}
    (hf : ∀ m, f ∈ W.maps V ℓ hℓ m) : ∃ v ∈ (W.sp V ℓ hℓ).smooth, ∀ y, W.ev V hℓ 0 y v = f y := by
  choose v hv using fun m => EndSystem.exists_ev (hf m)
  refine ⟨v 0, (W.sp V ℓ hℓ).mem_smooth_iff.2 fun m => ⟨v m, EndSystem.ev_injective fun y => ?_⟩, hv 0⟩
  rw [EndSystem.ev_toBase, hv, hv]

section Total

variable [Fintype (FreePunct B)] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

include hB in
/-- The families vanish near the nodes. -/
theorem IsStdFam.near_node {A : NPar B → (NodedSurface.sigma Y).S → V} {r : PEnd B → NPar B × ℝ → V} (h : IsStdFam 𝔅 A r) {x : (NodedSurface.sigma Y).S} (hx : x ∉ B.punct)
    (hx' : x ∈ (NodedSurface.sigma Y).nodalPts) : ∀ᶠ y in 𝓝 x, ∀ m : NPar B, A m y = 0 := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ z ∈ B.punct, y ∉ (𝔅.chart z).symm '' closedBall 0 1 := by
    refine (eventually_all_finite hB.finite_punct).2 fun z hz => ?_
    refine (isClosed_disc (𝔅.isHolChart (Or.inl hz)).2).isOpen_compl.mem_nhds fun hcon => ?_
    exact Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inr hx') (Or.inl hz) fun h => hx (h ▸ hz)) (𝔅.mem_disc (Or.inr hx')) hcon
  filter_upwards [h1] with y hy m
  exact h.off m y fun e => hy _ e.pt_mem

variable [FiniteDimensional ℝ V]

variable (hB) in
/-- **A smooth function which is constant near the punctures** is the sum of a family with constant loops and a smooth point. -/
theorem exists_const_split {χ : (NodedSurface.sigma Y).S → V} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ χ) (hn : ∀ x ∈ (endSystem δ hB).pts, ∀ᶠ y in 𝓝 x, χ y = χ x)
    (hD : ∀ x y, s(x, y) ∈ (endSystem δ hB).D → χ x = χ y) (𝔅 : BuildingDisks B) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m₀ : NPar B) :
    ∃ A : NPar B → (NodedSurface.sigma Y).S → V, IsStdFam 𝔅 A (fun e _ => χ e.pt) ∧ ∃ f ∈ ((endSystem δ hB).sp V ℓ hℓ).smooth,
      ∀ m, ∀ y ∉ B.punct, A m y + (endSystem δ hB).ev V hℓ 0 y f = χ y := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_loopFam (hB := hB) (𝔅 := 𝔅) (g := fun e _ => χ e.pt) fun e => contDiff_const
  have hA := hA₀.param (c := fun _ => m₀) contDiff_const
  let f : (NodedSurface.sigma Y).S → V := fun y => if y ∈ B.punct then 0 else χ y - A₀ m₀ y
  have hf1 : ∀ y ∈ B.punct, f y = 0 := fun y hy => if_pos hy
  have hf2 : ∀ y ∉ B.punct, f y = χ y - A₀ m₀ y := fun y hy => if_neg hy
  have hf3 : ∀ x ∈ B.punct, ∀ᶠ y in 𝓝 x, f y = 0 := fun x hx => by
    obtain ⟨e, rfl⟩ := PEnd.exists_pt hx
    obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) e.pt).exists_polar_nhds (hn e.pt (Or.inl hx))
    have h1 := eventually_nhdsWithin_iff.1 (NodedSurface.IsHolChart.eventually_of_polar_ge (P := fun y => f y = 0) (chart_hol (𝔅 := 𝔅) e.pt) (s := max s 1) fun p hp => by
      by_cases hy : (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p ∈ B.punct
      · exact hf1 _ hy
      · have h2 : 1 ≤ p.1 := (le_max_right _ _).trans hp
        rw [hf2 _ hy, hA₀.polar m₀ e p (by linarith), Real.smoothTransition.one_of_one_le h2, one_smul, show χ _ = _ from (hs p ((le_max_left _ _).trans hp)).2, sub_self])
    filter_upwards [h1] with y hy
    by_cases e1 : y = e.pt
    · rw [e1]; exact hf1 _ hx
    · exact hy e1
  have hf4 : ∀ x ∉ B.punct, ∀ᶠ y in 𝓝 x, f y = χ y - A₀ m₀ y := fun x hx => (hB.eventually_nhds hx).mono fun y hy => hf2 y hy.1
  have hnode : ∀ x ∈ (endSystem δ hB).pts, x ∉ B.punct → ∀ᶠ y in 𝓝 x, f y = χ x := fun x hx hxp => by
    filter_upwards [hf4 x hxp, hn x hx, hA₀.near_node (hB := hB) hxp (((mem_pts_iff hB).1 hx).resolve_left hxp)] with y h1 h2 h3
    rw [h1, h2, h3, sub_zero]
  have hfs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ f := fun x => by
    by_cases hx : x ∈ B.punct
    · exact (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq (hf3 x hx)
    · refine ContMDiffAt.congr_of_eventuallyEq ((hχ x).sub ?_) (hf4 x hx)
      exact ContMDiffAt.comp (g := fun q : NPar B × (NodedSurface.sigma Y).S => A₀ q.1 q.2) (f := fun y => (m₀, y)) x (hA₀.smooth (m₀, x) hx) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hfm : ∀ m, f ∈ (endSystem δ hB).maps V ℓ hℓ m := fun m => by
    refine smooth_mem_maps hfs (fun x hx => ?_) hf1 fun x y hxy => ?_
    · by_cases hxp : x ∈ B.punct
      · filter_upwards [hf3 x hxp] with y hy; rw [hy, hf1 x hxp]
      · filter_upwards [hnode x hx hxp] with y hy; rw [hy, (hnode x hx hxp).self_of_nhds]
    · rw [(hnode x ((endSystem δ hB).mem_pts_left hxy) (hxy.2 x (Sym2.mem_mk_left _ _))).self_of_nhds,
        (hnode y ((endSystem δ hB).mem_pts_right hxy) (hxy.2 y (Sym2.mem_mk_right _ _))).self_of_nhds, hD x y hxy]
  obtain ⟨v, hv, hv'⟩ := exists_smooth_ev hfm
  exact ⟨_, hA, v, hv, fun m y hy => by rw [hv', hf2 y hy, add_sub_cancel]⟩

end Total

/-! ## 2. The input of the superposition -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F}

section Input

variable [Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} (D : ParField 𝔅 S v₀)

open Classical in
/-- **The family `(χ, Φ ∘ u, q_n, D_n, x)`**, `x` in the weighted space. -/
theorem exists_input (h₀ : IsCenter 𝔅 L v₀) (hs : ZSp.rest v₀ ∈ ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)).smooth) :
    ∃ A : NPar B → (NodedSurface.sigma Y).S → (P → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (PEnd B → F) × (Fin N → ℝ),
      IsStdFam 𝔅 A (fun e q => (S.χ e.pt, emC L (L.γ e.pt (angE e (ZSp.par v₀, q.2))), emC L (L.γ e.pt (angE e q)), Pi.single e (loopDiff L κ (ZSp.par v₀) e q), 0)) ∧
      ∃ T : ((endSystem δ hB).sp (Fin N → ℝ) 3 (Nat.le_succ 2)) 0 → ((endSystem δ hB).sp ((P → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (PEnd B → F) × (Fin N → ℝ)) 3 (Nat.le_succ 2)) 0,
        IsScSmooth (E := (endSystem δ hB).sp (Fin N → ℝ) 3 (Nat.le_succ 2)) (F := (endSystem δ hB).sp ((P → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (PEnd B → F) × (Fin N → ℝ)) 3 (Nat.le_succ 2)) univ T ∧
        ∀ m x, ∀ y ∉ B.punct, A m y + (endSystem δ hB).ev _ (Nat.le_succ 2) 0 y (T x) =
          (S.χ y, emC L (B.u y), crdN N (stdMap 𝔅 L m y).2, D.D m y, (endSystem δ hB).ev (Fin N → ℝ) (Nat.le_succ 2) 0 y x) := by
  have h2 : 2 ≤ 3 := Nat.le_succ 2
  let V := (P → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (PEnd B → F) × (Fin N → ℝ)
  obtain ⟨C, hC, f, hf, hfv⟩ := exists_const_split hB S.smooth_χ (fun x hx => S.χ_const x (S.sub x hx)) S.χ_pair 𝔅 h2 (ZSp.par v₀)
  have hstd := (isStdFam_stdMap (𝔅 := 𝔅) hB L).clm (crdN N).toContinuousLinearMap
  have h0 : IsStdFam 𝔅 (fun _ _ => (0 : Fin N → ℝ)) fun _ _ => 0 := by
    have := hstd.clm (0 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)); simpa using this
  have hA := hC.prodMk ((hstd.param (c := fun _ => ZSp.par v₀) contDiff_const).prodMk (hstd.prodMk (D.std_D.prodMk h0)))
  let l₁ : (P → ℝ) →L[ℝ] V := ContinuousLinearMap.inl ℝ _ _
  let l₂ : (ℝ × RN N) →L[ℝ] V := (ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inl ℝ _ _).comp ((crdN N).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (RN N))))
  let l₃ : (Fin N → ℝ) →L[ℝ] V := (ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)))
  obtain ⟨T₁, hT₁⟩ := (endSystem δ hB).exists_clmOp h2 l₁
  obtain ⟨T₂, hT₂⟩ := (endSystem δ hB).exists_clmOp h2 l₂
  obtain ⟨T₃, hT₃⟩ := (endSystem δ hB).exists_clmOp h2 l₃
  have hu := isScDomain_univ ((endSystem δ hB).sp (Fin N → ℝ) 3 h2)
  refine ⟨fun m y => (C m y, crdN N (stdMap 𝔅 L (ZSp.par v₀) y).2, crdN N (stdMap 𝔅 L m y).2, D.D m y, 0), hA, fun x => (T₁ 0 f + T₂ 0 (ZSp.rest v₀)) + T₃ 0 x, (isScSmooth_const' hu (Submodule.add_mem _ (op_mem_smooth T₁ hf) (op_mem_smooth T₂ hs))).add hu (T₃.isScSmooth hu), fun m x y hy => ?_⟩
  rw [map_add, map_add, hT₁, hT₂, hT₃]
  have h3 : emC L (B.u y) = crdN N (stdMap 𝔅 L (ZSp.par v₀) y).2 + crdN N ((endSystem δ hB).ev (ℝ × RN N) h2 0 y (ZSp.rest v₀)).2 := by
    rw [emC_center h₀ hy, mapOf_eq, Prod.snd_add, map_add, add_comm]
  rw [h3, ← hfv m y hy]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · change C m y + ((_ + 0) + 0) = _; rw [add_zero, add_zero]; rfl
  · change _ + ((0 + _) + 0) = _; rw [zero_add, add_zero]; rfl
  · change _ + (((0 : Fin N → ℝ) + 0) + 0) = _; rw [add_zero, add_zero, add_zero]
  · change _ + (((0 : PEnd B → F) + 0) + 0) = _; rw [add_zero, add_zero, add_zero]
  · change (0 : Fin N → ℝ) + ((0 + 0) + _) = _; rw [zero_add, zero_add, zero_add]; rfl

end Input

/-! ## 3. The maps `Θ` and `Θ⁻` -/

variable (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u)

/-- **The space of the parameters and the sections.** -/
def SecSp : ScBanach :=
  haveI := hB.fintypeFree
  (ScBanach.const (NPar B)).prod (sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2))

namespace SecSp

variable {𝒜 h}

/-- The element `(n, h)`. -/
def mk (m : NPar B) (x : (sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) 0) : (SecSp 𝒜 h) 0 := (m, x)

/-- The parameters. -/
def par (p : (SecSp 𝒜 h) 0) : NPar B := p.1

/-- The section. -/
def sect (p : (SecSp 𝒜 h) 0) : (sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) 0 := p.2

/-- The value of the section at a point. -/
def val (p : (SecSp 𝒜 h) 0) (y : (NodedSurface.sigma Y).S) : ℝ × (Fin N → ℝ) := sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y (sect p)

theorem ext {p q : (SecSp 𝒜 h) 0} (h1 : par p = par q) (h2 : ∀ y, val p y = val q y) : p = q := Prod.ext h1 (sev_inj _ h2)

/-- The values are tangent. -/
theorem val_tan (p : (SecSp 𝒜 h) 0) (y : (NodedSurface.sigma Y).S) : ∃ v : E, (val p y).2 = tanMap E (emC L) (B.u y) v := by
  obtain ⟨b, v, h1⟩ := 𝒜.exists_tv_of (sev_proj (isMatched_mapBundle 𝒜 h) (sect p) y)
  exact ⟨v, congrArg Prod.snd h1⟩

theorem val_punct (p : (SecSp 𝒜 h) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.punct) : val p y = 0 := (sev_mem (isMatched_mapBundle 𝒜 h) (sect p)).1.2.1 y hy

end SecSp

/-- The identification of `ℝ × ℝ^{Fin N}` and `ℝ × ℝᴺ`. -/
def cvT (N : ℕ) : (ℝ × (Fin N → ℝ)) ≃L[ℝ] ℝ × RN N := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (crdN N).symm

lemma cvT_apply (x : ℝ × (Fin N → ℝ)) : cvT N x = (x.1, (crdN N).symm x.2) := rfl

variable {𝒜 h}

/-- **The coordinates of the space of maps by sections along the building.** -/
structure SecMap [Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} (D : ParField 𝔅 S v₀) (𝒜 : Ambient J (emC L))
    (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) where
  O : Set (NPar B)
  isOpen_O : IsOpen O
  mem_O : ZSp.par v₀ ∈ O
  /-- the map `Θ` -/
  fwd : (SecSp 𝒜 h) 0 → (ZSp δ hB N) 0
  smooth_fwd : IsScSmooth (E := SecSp 𝒜 h) (F := ZSp δ hB N) {p | SecSp.par p ∈ O} fwd
  par_fwd : ∀ p, ZSp.par (fwd p) = SecSp.par p
  mapOf_fwd : ∀ p, SecSp.par p ∈ O → ∀ y ∉ B.punct, mapOf δ 𝔅 L hB (fwd p) y = cvT N (S.map B.a y (D.fld 𝒜 (SecSp.par p) y + SecSp.val p y))
  /-- the map `Θ⁻` -/
  inv : (ZSp δ hB N) 0 → (SecSp 𝒜 h) 0
  smooth_inv : IsScSmooth (E := ZSp δ hB N) (F := SecSp 𝒜 h) {v | ZSp.par v ∈ O} inv
  par_inv : ∀ v, SecSp.par (inv v) = ZSp.par v
  /-- `Θ⁻ Θ = id`, at every point by itself -/
  left_at : ∃ ρ > 0, ∀ p v, SecSp.par p ∈ O → ZSp.par v ∈ O → ∀ y ∉ B.punct, ‖(D.fld 𝒜 (SecSp.par p) y + SecSp.val p y).2‖ < ρ → mapOf δ 𝔅 L hB v y = mapOf δ 𝔅 L hB (fwd p) y →
    D.fld 𝒜 (ZSp.par v) y + SecSp.val (inv v) y = D.fld 𝒜 (SecSp.par p) y + SecSp.val p y
  /-- `Θ Θ⁻ = id` for values in `ℝ × Q` near `ũ₀`, at every point by itself -/
  right_at : ∃ r > 0, ∀ v, ZSp.par v ∈ O → ∀ y ∉ B.punct, (mapOf δ 𝔅 L hB v y).2 ∈ range L.emb → ‖crdN N (mapOf δ 𝔅 L hB v y).2 - emC L (B.u y)‖ < r →
    mapOf δ 𝔅 L hB (fwd (inv v)) y = mapOf δ 𝔅 L hB v y

/-- Elements with the same parameters and the same map off the punctures are equal. -/
theorem zsp_ext {v w : (ZSp δ hB N) 0} (h1 : ZSp.par v = ZSp.par w) (h2 : ∀ y ∉ B.punct, mapOf δ 𝔅 L hB v y = mapOf δ 𝔅 L hB w y) : v = w := by
  refine ZSp.ext h1 (EndSystem.ev_injective fun y => ?_)
  by_cases hy : y ∈ B.punct
  · exact ((EndSystem.ev_mem _).2.1 _ hy).trans ((EndSystem.ev_mem _).2.1 _ hy).symm
  · have h3 := h2 y hy
    rw [mapOf_eq, mapOf_eq, h1] at h3
    exact add_right_cancel h3

namespace SecMap

variable [Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} {D : ParField 𝔅 S v₀} (M : SecMap D 𝒜 h)

/-- **`Θ⁻ Θ = id`** for small sections. -/
theorem left : ∃ ρ > 0, ∀ p, SecSp.par p ∈ M.O → (∀ y ∉ B.punct, ‖(D.fld 𝒜 (SecSp.par p) y + SecSp.val p y).2‖ < ρ) → M.inv (M.fwd p) = p := by
  obtain ⟨ρ, hρ, h1⟩ := M.left_at
  refine ⟨ρ, hρ, fun p hp hs => SecSp.ext ((M.par_inv _).trans (M.par_fwd _)) fun y => ?_⟩
  by_cases hy : y ∈ B.punct
  · rw [SecSp.val_punct _ hy, SecSp.val_punct _ hy]
  · have h2 := h1 p (M.fwd p) hp (by rw [M.par_fwd]; exact hp) y hy (hs y hy) rfl
    rw [M.par_fwd] at h2
    exact add_left_cancel h2

/-- **`Θ Θ⁻ = id`** on the maps near `ũ₀` with values in `ℝ × Q`. -/
theorem right : ∃ r > 0, ∀ v, ZSp.par v ∈ M.O → (∀ y ∉ B.punct, (mapOf δ 𝔅 L hB v y).2 ∈ range L.emb ∧ ‖crdN N (mapOf δ 𝔅 L hB v y).2 - emC L (B.u y)‖ < r) → M.fwd (M.inv v) = v := by
  obtain ⟨r, hr, h1⟩ := M.right_at
  exact ⟨r, hr, fun v hv hs => zsp_ext (𝔅 := 𝔅) (L := L) ((M.par_fwd _).trans (M.par_inv _)) fun y hy => h1 v hv y hy (hs y hy).1 (hs y hy).2⟩

end SecMap

/-- The input space of the superposition. -/
abbrev InV (N : ℕ) (P : Finset (NodedSurface.sigma Y).S) (B : BuildingData H (NodedSurface.sigma Y)) (F : Type) : Type :=
  (P → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (PEnd B → F) × (Fin N → ℝ)

section Pieces

variable [inst : Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} (D : ParField 𝔅 S v₀) (𝒜)

lemma contDiff_lamV : ContDiff ℝ ∞ fun z : InV N P B F => D.lam 𝒜 z.2.1 z.2.2.2.1 :=
  (D.contDiff_lam 𝒜).comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))

open Classical in
/-- **The part of `Θ` in the weighted space.** -/
theorem exists_fwdRest (h₀ : IsCenter 𝔅 L v₀) (hs : ZSp.rest v₀ ∈ ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)).smooth) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u)
    {O : Set (NPar B)} (hO : IsOpen O)
    (hO1 : ∀ m ∈ O, ∀ e t, S.F.e (S.χ e.pt, emC L (L.γ e.pt (angE e (ZSp.par v₀, t))), D.lam 𝒜 (emC L (L.γ e.pt (angE e (ZSp.par v₀, t)))) (Pi.single e (loopDiff L κ (ZSp.par v₀) e (m, t)))) =
      emC L (L.γ e.pt (angE e (m, t)))) :
    ∃ R : (SecSp 𝒜 h) 0 → ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)) 0,
      IsScSmooth (E := SecSp 𝒜 h) (F := (endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)) {p | SecSp.par p ∈ O} R ∧
      ∀ p, SecSp.par p ∈ O → ∀ y ∉ B.punct, (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (R p) = (((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest v₀)).1 + (SecSp.val p y).1,
        (crdN N).symm (S.F.e (S.χ y, emC L (B.u y), D.lam 𝒜 (emC L (B.u y)) (D.D (SecSp.par p) y) + (SecSp.val p y).2)) - (stdMap 𝔅 L (SecSp.par p) y).2) := by
  obtain rfl : inst = hB.fintypeFree := Subsingleton.elim _ _
  let _ := hB.fintypeFree
  have h2 : 2 ≤ 3 := Nat.le_succ 2
  have hM := isMatched_mapBundle 𝒜 h
  obtain ⟨A, hA, T, hT, hTv⟩ := exists_input D h₀ hs
  have hstd := (isStdFam_stdMap (𝔅 := 𝔅) hB L).clm (crdN N).toContinuousLinearMap
  let g : InV N P B F → Fin N → ℝ := fun z => S.F.e (z.1, z.2.1, D.lam 𝒜 z.2.1 z.2.2.2.1 + z.2.2.2.2)
  have hg : ContDiff ℝ ∞ g := S.F.smooth.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_lamV 𝒜 D).add (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))))
  obtain ⟨N₁, hN₁, hN₁v⟩ := exists_superStd hB (δ := δ) h2 hA hstd hg hO fun e m hm t => by
    change S.F.e (S.χ e.pt, _, D.lam 𝒜 _ _ + 0) = _
    rw [add_zero]; exact hO1 m hm e t
  have hDS : IsScDomain (SecSp 𝒜 h) {p | SecSp.par p ∈ O} := Neck.isScDomain_famDom hO
  have s1 : IsScSmooth (E := SecSp 𝒜 h) (F := ScBanach.const (NPar B)) {p | SecSp.par p ∈ O} SecSp.par := (ScBanach.prodFstOp (ScBanach.const (NPar B)) (sec hM 3 h2)).isScSmooth hDS
  have s2 : IsScSmooth (E := SecSp 𝒜 h) (F := sec hM 3 h2) {p | SecSp.par p ∈ O} SecSp.sect := (ScBanach.prodSndOp (ScBanach.const (NPar B)) (sec hM 3 h2)).isScSmooth hDS
  obtain ⟨Ti, hTi⟩ := exists_secIncl hM h2
  obtain ⟨k₀, hk₀⟩ := (endSystem δ hB).exists_clmOp h2 (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))
  obtain ⟨k₁, hk₁⟩ := (endSystem δ hB).exists_clmOp h2 ((ContinuousLinearMap.inl ℝ ℝ (RN N)).comp (ContinuousLinearMap.fst ℝ ℝ (RN N)))
  obtain ⟨k₂, hk₂⟩ := (endSystem δ hB).exists_clmOp h2 ((ContinuousLinearMap.inl ℝ ℝ (RN N)).comp (ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ)))
  obtain ⟨k₃, hk₃⟩ := (endSystem δ hB).exists_clmOp h2 ((ContinuousLinearMap.inr ℝ ℝ (RN N)).comp (crdN N).symm.toContinuousLinearMap)
  have opS : ∀ {G G' : ScBanach} (U : ScOperator G G') {f : (SecSp 𝒜 h) 0 → G 0}, IsScSmooth (E := SecSp 𝒜 h) (F := G) {p | SecSp.par p ∈ O} f →
      IsScSmooth (E := SecSp 𝒜 h) (F := G') {p | SecSp.par p ∈ O} fun p => U 0 (f p) := fun U _ hf =>
    IsScSmooth.comp hDS (isScDomain_univ _) (U.isScSmooth (isScDomain_univ _)) hf (mapsTo_univ _ _)
  refine ⟨fun p => (k₁ 0 (ZSp.rest v₀) + k₂ 0 (Ti 0 (SecSp.sect p))) + k₃ 0 (N₁ (SecSp.par p, T (k₀ 0 (Ti 0 (SecSp.sect p))))), ?_, fun p hp y hy => ?_⟩
  · refine IsScSmooth.add hDS (IsScSmooth.add hDS (isScSmooth_const' hDS (op_mem_smooth k₁ hs)) (opS k₂ (opS Ti s2))) (opS k₃ ?_)
    exact IsScSmooth.comp hDS (Neck.isScDomain_famDom hO) hN₁ (s1.scPair hDS (IsScSmooth.comp hDS (isScDomain_univ _) hT (opS k₀ (opS Ti s2)) (mapsTo_univ _ _))) fun p hp => hp
  · rw [map_add, map_add, hk₁, hk₂, hk₃, hN₁v _ hp _ y hy, hTv _ _ y hy, hk₀, hTi]
    refine Prod.ext ?_ ?_
    · change _ + _ + 0 = _; rw [add_zero]; rfl
    · change (0 : RN N) + 0 + (crdN N).symm (_ - crdN N _) = _
      rw [add_zero, zero_add, map_sub, (crdN N).symm_apply_apply]; rfl

open Classical in
/-- **The part of `Θ⁻` in the weighted space**, before the projection to the sections. -/
theorem exists_invRest (h₀ : IsCenter 𝔅 L v₀) (hs : ZSp.rest v₀ ∈ ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)).smooth)
    {iv : (P → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) → Fin N → ℝ} (hiv : ContDiff ℝ ∞ iv) {O : Set (NPar B)} (hO : IsOpen O)
    (hO1 : ∀ m ∈ O, ∀ e t, iv (S.χ e.pt, emC L (L.γ e.pt (angE e (ZSp.par v₀, t))), emC L (L.γ e.pt (angE e (m, t)))) =
      D.lam 𝒜 (emC L (L.γ e.pt (angE e (ZSp.par v₀, t)))) (Pi.single e (loopDiff L κ (ZSp.par v₀) e (m, t)))) :
    ∃ R : (ZSp δ hB N) 0 → ((endSystem δ hB).sp (ℝ × (Fin N → ℝ)) 3 (Nat.le_succ 2)) 0,
      IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (ℝ × (Fin N → ℝ)) 3 (Nat.le_succ 2)) {v | ZSp.par v ∈ O} R ∧
      ∀ v, ZSp.par v ∈ O → ∀ y ∉ B.punct, (endSystem δ hB).ev (ℝ × (Fin N → ℝ)) (Nat.le_succ 2) 0 y (R v) =
        (((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest v)).1 - ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest v₀)).1,
          iv (S.χ y, emC L (B.u y), crdN N (mapOf δ 𝔅 L hB v y).2) - D.lam 𝒜 (emC L (B.u y)) (D.D (ZSp.par v) y)) := by
  obtain rfl : inst = hB.fintypeFree := Subsingleton.elim _ _
  let _ := hB.fintypeFree
  have h2 : 2 ≤ 3 := Nat.le_succ 2
  obtain ⟨A, hA, T, hT, hTv⟩ := exists_input D h₀ hs
  have hstd := (isStdFam_stdMap (𝔅 := 𝔅) hB L).clm (crdN N).toContinuousLinearMap
  have h00 : IsStdFam 𝔅 (fun _ _ => (0 : Fin N → ℝ)) fun _ _ => 0 := by
    have := hstd.clm (0 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)); simpa using this
  let g : InV N P B F → Fin N → ℝ := fun z => iv (z.1, z.2.1, z.2.2.1 + z.2.2.2.2) - D.lam 𝒜 z.2.1 z.2.2.2.1
  have hg : ContDiff ℝ ∞ g := (hiv.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).add (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))))).sub (contDiff_lamV 𝒜 D)
  obtain ⟨N₂, hN₂, hN₂v⟩ := exists_superStd hB (δ := δ) h2 hA h00 hg hO fun e m hm t => by
    change iv (S.χ e.pt, _, emC L _ + 0) - D.lam 𝒜 _ _ = 0
    rw [add_zero, sub_eq_zero]; exact hO1 m hm e t
  have hDZ : IsScDomain (ZSp δ hB N) {v | ZSp.par v ∈ O} := Neck.isScDomain_famDom hO
  have z1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) {v | ZSp.par v ∈ O} ZSp.par := (ScBanach.prodFstOp (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 h2)).isScSmooth hDZ
  have z2 : IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (ℝ × RN N) 3 h2) {v | ZSp.par v ∈ O} ZSp.rest :=
    (ScBanach.prodSndOp (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 h2)).isScSmooth hDZ
  obtain ⟨l₁, hl₁⟩ := (endSystem δ hB).exists_clmOp h2 ((ContinuousLinearMap.inl ℝ ℝ (Fin N → ℝ)).comp (ContinuousLinearMap.fst ℝ ℝ (RN N)))
  obtain ⟨l₂, hl₂⟩ := (endSystem δ hB).exists_clmOp h2 ((crdN N).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (RN N)))
  obtain ⟨l₃, hl₃⟩ := (endSystem δ hB).exists_clmOp h2 (ContinuousLinearMap.inr ℝ ℝ (Fin N → ℝ))
  have opZ : ∀ {G G' : ScBanach} (U : ScOperator G G') {f : (ZSp δ hB N) 0 → G 0}, IsScSmooth (E := ZSp δ hB N) (F := G) {p | ZSp.par p ∈ O} f →
      IsScSmooth (E := ZSp δ hB N) (F := G') {p | ZSp.par p ∈ O} fun p => U 0 (f p) := fun U _ hf =>
    IsScSmooth.comp hDZ (isScDomain_univ _) (U.isScSmooth (isScDomain_univ _)) hf (mapsTo_univ _ _)
  refine ⟨fun v => (l₁ 0 (ZSp.rest v) - l₁ 0 (ZSp.rest v₀)) + l₃ 0 (N₂ (ZSp.par v, T (l₂ 0 (ZSp.rest v)))), ?_, fun v hv y hy => ?_⟩
  · refine IsScSmooth.add hDZ (IsScSmooth.sub hDZ (opZ l₁ z2) (isScSmooth_const' hDZ (op_mem_smooth l₁ hs))) (opZ l₃ ?_)
    exact IsScSmooth.comp hDZ (Neck.isScDomain_famDom hO) hN₂ (z1.scPair hDZ (IsScSmooth.comp hDZ (isScDomain_univ _) hT (opZ l₂ z2) (mapsTo_univ _ _))) fun p hp => hp
  · rw [map_add, map_sub, hl₁, hl₁, hl₃, hN₂v _ hv _ y hy, hTv _ _ y hy, hl₂, mapOf_eq]
    refine Prod.ext ?_ ?_
    · change _ - _ + 0 = _; rw [add_zero]; rfl
    · change (0 : Fin N → ℝ) - 0 + (iv (_, _, crdN N _ + crdN N _) - _ - 0) = _
      rw [sub_zero, zero_add, sub_zero, ← map_add, add_comm (stdMap 𝔅 L (ZSp.par v) y).2]; rfl

end Pieces

/-- **Existence of the coordinates.** -/
theorem exists_secMap [inst : Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} (D : ParField 𝔅 S v₀) (h₀ : IsCenter 𝔅 L v₀)
    (hs : ZSp.rest v₀ ∈ ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)).smooth) (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) :
    Nonempty (SecMap D 𝒜 h) := by
  classical
  obtain rfl : inst = hB.fintypeFree := Subsingleton.elim _ _
  let _ := hB.fintypeFree
  have h2 : 2 ≤ 3 := Nat.le_succ 2
  have hM := isMatched_mapBundle 𝒜 h
  obtain ⟨K₀, hK₀, huK⟩ := exists_compact_values h fun x hx => ⟨κ x, by obtain ⟨K, k1, k2, k3, -⟩ := S.near x (S.sub x hx); exact ⟨K, k1, k2, k3⟩⟩
  let K := K₀ ∪ ⋃ e, D.K e
  have hK : IsCompact K := hK₀.union (isCompact_iUnion fun e => D.K_compact e)
  have hγK : ∀ (e : PEnd B) θ, L.γ e.pt θ ∈ K := fun e θ => Or.inr (mem_iUnion.2 ⟨e, D.K_loop e θ⟩)
  obtain ⟨iv, hiv, ⟨r, hr, hr'⟩, ρ, hρ, hρ'⟩ := S.F.exists_globalInverse 𝒜.emb S.isCompact_range hK
  obtain ⟨O, hO1, hO, hmO⟩ := _root_.eventually_nhds_iff.1 (D.loop_eq 𝒜 hρ)
  obtain ⟨R₁, hR₁, hR₁v⟩ := exists_fwdRest 𝒜 D h₀ hs h hO fun m hm e t => by
    obtain ⟨v, a1, a2, a3⟩ := hO1 m hm e t
    rw [a1, a3]
  obtain ⟨R₂, hR₂, hR₂v⟩ := exists_invRest 𝒜 D h₀ hs hiv hO fun m hm e t => by
    obtain ⟨v, a1, a2, a3⟩ := hO1 m hm e t
    rw [← a3, a1, hρ' _ (mem_range_self _) _ (hγK _ _) v a2]
  have hDS : IsScDomain (SecSp 𝒜 h) {p | SecSp.par p ∈ O} := Neck.isScDomain_famDom hO
  have hDZ : IsScDomain (ZSp δ hB N) {v | ZSp.par v ∈ O} := Neck.isScDomain_famDom hO
  have s1 : IsScSmooth (E := SecSp 𝒜 h) (F := ScBanach.const (NPar B)) {p | SecSp.par p ∈ O} SecSp.par := (ScBanach.prodFstOp (ScBanach.const (NPar B)) (sec hM 3 h2)).isScSmooth hDS
  have z1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) {v | ZSp.par v ∈ O} ZSp.par := (ScBanach.prodFstOp (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 h2)).isScSmooth hDZ
  have ha : ∀ y ∉ B.punct, B.a y = ((endSystem δ hB).ev (ℝ × RN N) h2 0 y (ZSp.rest v₀)).1 + (stdMap 𝔅 L (ZSp.par v₀) y).1 := fun y hy => by
    have := congrArg Prod.fst (h₀.1 y hy); rw [mapOf_eq] at this; exact this.symm
  let fwd : (SecSp 𝒜 h) 0 → (ZSp δ hB N) 0 := fun p => ZSp.mk (SecSp.par p) (R₁ p)
  have hfwd : ∀ p, SecSp.par p ∈ O → ∀ y ∉ B.punct, mapOf δ 𝔅 L hB (fwd p) y = cvT N (S.map B.a y (D.fld 𝒜 (SecSp.par p) y + SecSp.val p y)) := fun p hp y hy => by
    rw [mapOf_eq, ZSp.rest_mk, ZSp.par_mk, hR₁v p hp y hy, cvT_apply]
    refine Prod.ext ?_ ?_
    · change _ + _ + (stdMap 𝔅 L _ y).1 = B.a y + (((stdMap 𝔅 L _ y).1 - (stdMap 𝔅 L _ y).1) + _)
      rw [ha y hy]; ring
    · exact sub_add_cancel _ _
  obtain ⟨Tp, hTp⟩ := exists_toSec hM h2
  let inv : (ZSp δ hB N) 0 → (SecSp 𝒜 h) 0 := fun v => SecSp.mk (ZSp.par v) (Tp 0 (R₂ v))
  have hinv : ∀ v y, SecSp.val (inv v) y = 𝒜.aP (emC L (B.u y)) ((endSystem δ hB).ev (ℝ × (Fin N → ℝ)) h2 0 y (R₂ v)) := fun v y => hTp 0 _ y
  have hsm : IsScSmooth (E := ZSp δ hB N) (F := sec hM 3 h2) {v | ZSp.par v ∈ O} fun v => Tp 0 (R₂ v) :=
    IsScSmooth.comp hDZ (isScDomain_univ _) (Tp.isScSmooth (isScDomain_univ _)) hR₂ (mapsTo_univ _ _)
  refine ⟨⟨O, hO, hmO, fwd, s1.scPair hDS hR₁, fun _ => rfl, hfwd, inv, z1.scPair hDZ hsm, fun _ => rfl, ⟨ρ, hρ, fun p v hp hv y hy h7 hpv => ?_⟩, r, hr, fun v hv y hy h3 h4 => ?_⟩⟩
  · obtain ⟨v₁, h3⟩ := D.fld_tan 𝒜 (SecSp.par p) y
    obtain ⟨v₂, h4⟩ := SecSp.val_tan p y
    obtain ⟨v₃, h9⟩ := D.fld_tan 𝒜 (ZSp.par v) y
    have h5 : (D.fld 𝒜 (SecSp.par p) y + SecSp.val p y).2 = tanMap E (emC L) (B.u y) (v₁ + v₂) := by rw [Prod.snd_add, h3, h4, map_add]
    have h6 : crdN N (mapOf δ 𝔅 L hB v y).2 = S.F.e (S.χ y, emC L (B.u y), tanMap E (emC L) (B.u y) (v₁ + v₂)) := by
      rw [hpv, hfwd p hp y hy, cvT_apply, ← h5]; exact (crdN N).apply_symm_apply _
    rw [h5] at h7
    have h8 : SecSp.val (inv v) y = (((endSystem δ hB).ev (ℝ × RN N) h2 0 y (ZSp.rest v)).1 - ((endSystem δ hB).ev (ℝ × RN N) h2 0 y (ZSp.rest v₀)).1,
        tanMap E (emC L) (B.u y) (v₁ + v₂) - tanMap E (emC L) (B.u y) v₃) := by
      rw [hinv, hR₂v v hv y hy, h6, hρ' _ (mem_range_self _) _ (Or.inl (huK y hy)) _ h7]
      change 𝒜.aP _ (_, _ - (D.fld 𝒜 (ZSp.par v) y).2) = _
      rw [h9, ← map_sub]
      exact 𝒜.aP_tv _ _
    rw [h8]
    refine Prod.ext ?_ ?_
    · have h10 := congrArg Prod.fst hpv
      rw [hfwd p hp y hy, mapOf_eq, Prod.fst_add] at h10
      replace h10 : ((endSystem δ hB).ev (ℝ × RN N) h2 0 y (ZSp.rest v)).1 + (stdMap 𝔅 L (ZSp.par v) y).1 = B.a y + (D.fld 𝒜 (SecSp.par p) y + SecSp.val p y).1 := h10
      rw [ha y hy] at h10
      change ((stdMap 𝔅 L (ZSp.par v) y).1 - (stdMap 𝔅 L (ZSp.par v₀) y).1) + (_ - _) = (D.fld 𝒜 (SecSp.par p) y + SecSp.val p y).1
      linarith
    · rw [h5]
      change (D.fld 𝒜 (ZSp.par v) y).2 + (_ - _) = _
      rw [h9, add_sub_cancel]
  · obtain ⟨q', h3⟩ := h3
    have h3' : crdN N (mapOf δ 𝔅 L hB v y).2 = emC L q' := by rw [← h3]; rfl
    rw [h3'] at h4
    obtain ⟨v₁, h5, h6⟩ := hr' _ (mem_range_self y) _ (Or.inl (huK y hy)) q' h4
    obtain ⟨v₂, h7⟩ := D.fld_tan 𝒜 (ZSp.par v) y
    have h8 : SecSp.val (inv v) y = (((endSystem δ hB).ev (ℝ × RN N) h2 0 y (ZSp.rest v)).1 - ((endSystem δ hB).ev (ℝ × RN N) h2 0 y (ZSp.rest v₀)).1,
        tanMap E (emC L) (B.u y) v₁ - tanMap E (emC L) (B.u y) v₂) := by
      rw [hinv, hR₂v v hv y hy, h3', h5]
      change 𝒜.aP _ (_, _ - (D.fld 𝒜 (ZSp.par v) y).2) = _
      rw [h7, ← map_sub]
      exact 𝒜.aP_tv _ _
    rw [hfwd (inv v) hv y hy, cvT_apply]
    refine Prod.ext ?_ ?_
    · change B.a y + (((stdMap 𝔅 L (ZSp.par v) y).1 - (stdMap 𝔅 L (ZSp.par v₀) y).1) + (SecSp.val (inv v) y).1) = _
      rw [h8, ha y hy, mapOf_eq, Prod.fst_add]
      ring
    · change (crdN N).symm (S.F.e (S.χ y, emC L (B.u y), (D.fld 𝒜 (ZSp.par v) y).2 + (SecSp.val (inv v) y).2)) = _
      rw [h8, h7]
      change (crdN N).symm (S.F.e (S.χ y, emC L (B.u y), _ + (_ - _))) = _
      rw [add_sub_cancel, h6, ← h3', (crdN N).symm_apply_apply]

/-! ## 4. Neighbourhoods of the centre -/

namespace SecSp

/-- The value of the section at a point as a continuous linear map. -/
def valL (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) (y : (NodedSurface.sigma Y).S) : (SecSp 𝒜 h) 0 →L[ℝ] ℝ × (Fin N → ℝ) :=
  let _ := hB.fintypeFree
  (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y).comp (ContinuousLinearMap.snd ℝ (NPar B) ((sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) 0))

@[simp] lemma valL_apply (y : (NodedSurface.sigma Y).S) (p : (SecSp 𝒜 h) 0) : valL 𝒜 h y p = val p y := rfl

/-- The centre. -/
def cen (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) (v₀ : (ZSp δ hB N) 0) : (SecSp 𝒜 h) 0 := mk (ZSp.par v₀) 0

@[simp] lemma par_cen : par (cen 𝒜 h v₀) = ZSp.par v₀ := rfl
@[simp] lemma val_cen (y : (NodedSurface.sigma Y).S) : val (cen 𝒜 h v₀) y = 0 := map_zero _

theorem continuous_par [Fintype (FreePunct B)] : Continuous (par (𝒜 := 𝒜) (h := h)) := by
  obtain rfl : ‹Fintype (FreePunct B)› = hB.fintypeFree := Subsingleton.elim _ _
  exact continuous_fst

theorem continuous_sect : Continuous (sect (𝒜 := 𝒜) (h := h)) := by
  let _ := hB.fintypeFree
  exact continuous_snd

/-- **The sections are uniformly small near the centre.** -/
theorem eventually_val {r : ℝ} (hr : 0 < r) : ∀ᶠ p in 𝓝 (cen 𝒜 h v₀), ∀ y, ‖val p y‖ < r := by
  have hM := isMatched_mapBundle 𝒜 h
  obtain ⟨C, hC⟩ := (endSystem δ hB).exists_bound (F := ℝ × (Fin N → ℝ)) 3 (Nat.le_succ 2) 0
  obtain ⟨Ti, hTi⟩ := exists_secIncl hM (Nat.le_succ 2)
  have h1 : ContinuousAt (fun p : (SecSp 𝒜 h) 0 => C * ‖Ti 0 (sect p)‖) (cen 𝒜 h v₀) :=
    (continuous_const.mul ((Ti 0).continuous.comp continuous_sect).norm).continuousAt
  have h2 : C * ‖Ti 0 (sect (cen 𝒜 h v₀))‖ < r := by
    rw [show sect (cen 𝒜 h v₀) = 0 from rfl, map_zero, norm_zero, mul_zero]; exact hr
  filter_upwards [h1.eventually_lt continuousAt_const h2] with p hp y
  refine lt_of_le_of_lt ?_ hp
  rw [val, ← hTi]
  exact hC (Ti 0 (sect p)) y

end SecSp

namespace SecMap

variable [Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} {D : ParField 𝔅 S v₀} (M : SecMap D 𝒜 h)

include M in
/-- The field and the section are uniformly small near the centre. -/
theorem eventually_sum {r : ℝ} (hr : 0 < r) : ∀ᶠ p in 𝓝 (SecSp.cen 𝒜 h v₀), SecSp.par p ∈ M.O ∧ ∀ y ∉ B.punct, ‖(D.fld 𝒜 (SecSp.par p) y + SecSp.val p y).2‖ < r := by
  obtain ⟨K₀, hK₀, huK⟩ := exists_compact_values h fun x hx => ⟨κ x, by obtain ⟨K, k1, k2, k3, -⟩ := S.near x (S.sub x hx); exact ⟨K, k1, k2, k3⟩⟩
  have hc := (SecSp.continuous_par (𝒜 := 𝒜) (h := h)).tendsto (SecSp.cen 𝒜 h v₀)
  filter_upwards [hc.eventually (M.isOpen_O.mem_nhds M.mem_O), hc.eventually (D.eventually_small 𝒜 hK₀ huK (half_pos hr)), SecSp.eventually_val (𝒜 := 𝒜) (h := h) (v₀ := v₀) (half_pos hr)]
    with p h1 h2 h3
  refine ⟨h1, fun y hy => ?_⟩
  have h4 := h2 y hy
  have h5 := (norm_snd_le (SecSp.val p y)).trans_lt (h3 y)
  rw [Prod.snd_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The centre is `ũ₀`. -/
theorem fwd_cen (h₀ : IsCenter 𝔅 L v₀) : M.fwd (SecSp.cen 𝒜 h v₀) = v₀ := by
  refine zsp_ext (𝔅 := 𝔅) (L := L) (M.par_fwd _) fun y hy => ?_
  rw [M.mapOf_fwd (SecSp.cen 𝒜 h v₀) M.mem_O y hy, SecSp.val_cen, SecSp.par_cen, D.fld_zero 𝒜 hy, add_zero, S.map_zero, cvT_apply, h₀.1 y hy]
  exact Prod.ext rfl ((crdN N).symm_apply_apply _)

/-- **`Θ⁻ Θ = id` near the centre.** -/
theorem eventually_left : ∀ᶠ p in 𝓝 (SecSp.cen 𝒜 h v₀), M.inv (M.fwd p) = p := by
  obtain ⟨ρ, hρ, h1⟩ := M.left
  filter_upwards [M.eventually_sum hρ] with p hp using h1 p hp.1 hp.2

/-- **`Θ Θ⁻ = id` on the maps near `ũ₀` with values in `ℝ × Q`.** -/
theorem eventually_right (h₀ : IsCenter 𝔅 L v₀) : ∀ᶠ v in 𝓝 v₀, v ∈ tgtSet 𝔅 L hB (range L.emb) → M.fwd (M.inv v) = v := by
  obtain ⟨r, hr, h1⟩ := M.right
  have h2 : IsOpen {q : RN N × RN N | ‖crdN N q.2 - crdN N q.1‖ < r} := isOpen_lt (by fun_prop) continuous_const
  have h3 : ∀ᶠ v in 𝓝 v₀, ZSp.par v ∈ M.O := by
    have hc : Continuous (ZSp.par (δ := δ) (hB := hB) (N := N)) := by
      obtain rfl : ‹Fintype (FreePunct B)› = hB.fintypeFree := Subsingleton.elim _ _
      exact continuous_fst
    exact hc.continuousAt.eventually_mem (M.isOpen_O.mem_nhds M.mem_O)
  have : T2Space Q := T2Space.of_injective_continuous 𝒜.emb.injective 𝒜.emb.contMDiff.continuous
  filter_upwards [eventually_pair (𝔅 := 𝔅) (L := L) h2 (fun q => by simpa using hr) (v₀ := v₀) (fun y hy => by rw [h₀.1 y hy]; exact mem_range_self _), h3] with v h4 h5 h6
  refine h1 v h5 fun y hy => ⟨h6 y hy, ?_⟩
  have h7 := h4 y hy
  rw [emC_center h₀ hy]; exact h7

/-- **The values of `Θ` near the centre are in `ℝ × Q`.** -/
theorem eventually_mem_tgtSet : ∀ᶠ p in 𝓝 (SecSp.cen 𝒜 h v₀), M.fwd p ∈ tgtSet 𝔅 L hB (range L.emb) := by
  obtain ⟨K₀, hK₀, huK⟩ := exists_compact_values h fun x hx => ⟨κ x, by obtain ⟨K, k1, k2, k3, -⟩ := S.near x (S.sub x hx); exact ⟨K, k1, k2, k3⟩⟩
  obtain ⟨ρ, hρ, h1⟩ := S.exists_ball (a := B.a) 𝒜.emb hK₀ huK
  filter_upwards [M.eventually_sum hρ] with p hp y hy
  obtain ⟨q, hq⟩ := h1 y hy _ (hp.2 y hy)
  rw [M.mapOf_fwd p hp.1 y hy, cvT_apply, ← hq]
  exact ⟨q, ((crdN N).symm_apply_apply _).symm⟩

/-- `Θ` is continuous at the centre. -/
theorem continuousAt_fwd : ContinuousAt M.fwd (SecSp.cen 𝒜 h v₀) := by
  refine ((M.smooth_fwd 1).isSc0.continuousOn_base _ M.mem_O).continuousAt ?_
  exact (M.isOpen_O.preimage SecSp.continuous_par).mem_nhds M.mem_O

end SecMap

end SFT.Filler
