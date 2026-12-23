import GWMemoir.P1Kz2

/-!
# The memoir's bundle charts of all four types for a compatible `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and formula
(3.9), for the target `(S², J)`, with `ψ : (S², jStd) → (S², J)` biholomorphic.  A bundle chart over
the objects `α` with the forms `ζ` has the image over the objects `ψ ∘ α` with the forms `dψ ∘ ζ`
(`GWMemoir.P1zbB.push`).

* **`p1kzZ_bundles_J`**: the images of the charts of the total family `GWMemoir.p1kzTot` are
  strongly compatible, with the section `∂̄_J`;
* `P1jcUnif.pu`, `P1jcUnif.pf`: the centre `ψ ∘ u` and the frame `dψ ∘ Θ`; `P1jcUnif.cen_push`,
  `P1jcUnif.cenC_push`: a centre `u` for the pulled back data gives the centre `ψ ∘ u`;
* `P1kzRepS`, `P1kzRepN`, `P1kzRepT`, `P1kzRepC`: the image of a bundle chart is the memoir's bundle
  chart for `J`: its objects are the maps `⊕_a exp_{ψu}(dψ Θη)`, and its vectors represent the
  forms `Γ(⊕_a ψu, ⊕_a exp_{ψu}(dψ Θη)) ⊕̂_a (dψ ∘ ξ)`;
  **`P1kwChartS.toJ`**, **`P1kwChartN.toJ`**, **`P1kxChartT.toJ`**, **`P1kyChartC.toJ`**: this holds
  for the charts for the pulled back data.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

variable {B : P1hiBase} {Q : P1hiExt B}

/-! ## 1. The total family -/

/-- **The bundle family with the memoir's bundle charts of all four types, for every compatible
`J`.**  For every smooth `J` compatible with `ω` there is a biholomorphic
`ψ : (S², jStd) → (S², J)`, and for every such `ψ` the images under `(α, ζ) ↦ (ψ ∘ α, dψ ∘ ζ)` of
the charts of the total family of `GWMemoir.p1kzZ_bundles` are strongly compatible, every vector
represents a form, which determines it, and the section represents `∂̄_J`; the bijection
`[α] ↦ [ψ ∘ α]` of `Z` is a homeomorphism and an sc-diffeomorphism in the charts. -/
theorem p1kzZ_bundles_J (hQ : P1kdEx Q) (J : AlmostComplexStructure E2 S2)
    (hJ : IsCompatible omS2 J) : Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
      (∀ a b, P1zbLoc ((p1kzTot B Q a).toB.push U ((p1jc_tame_iff J).2 hJ))
        ((p1kzTot B Q b).toB.push U ((p1jc_tame_iff J).2 hJ))) ∧
      (∀ a, ((p1kzTot B Q a).toB.push U ((p1jc_tame_iff J).2 hJ)).Good) ∧
      (∀ a x, ((p1kzTot B Q a).toB.push U ((p1jc_tame_iff J).2 hJ)).Rep ((p1kzTot B Q a).sec x)
        ((((p1kzTot B Q a).toB.push U ((p1jc_tame_iff J).2 hJ)).ob
          ((p1kzTot B Q a).toB.p ((p1kzTot B Q a).sec x))).dbar J)) ∧
      P1ksDiff U ((p1jc_tame_iff J).2 hJ) B Q := by
  obtain ⟨-, h1, h2, h3⟩ := p1kzZ_bundles (B := B) (Q := Q) hQ
  refine ⟨p1jc_exists_unif J, fun U => ⟨fun a b => (h1 a b).push U _, fun a => (h2 a).push U _,
    fun a x => ?_, p1ks_diff U _ hQ.nk⟩⟩
  have k := (P1zbB.push_rep U ((p1jc_tame_iff J).2 hJ) (p1kzTot B Q a).toB
    ((p1kzTot B Q a).sec x) _).2 (h3 a x)
  exact (congrArg (((p1kzTot B Q a).toB.push U ((p1jc_tame_iff J).2 hJ)).Rep
    ((p1kzTot B Q a).sec x)) (p1ksPost_dbar U ((p1jc_tame_iff J).2 hJ) _)).mp k

/-! ## 2. The centre and the frame for `J` -/

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)

/-- The centre `ψ ∘ u`. -/
def P1jcUnif.pu {Y : Type} (u : Y → S2) (z : Y) : S2 := U.ψ (u z)

/-- The frame `dψ ∘ Θ` along `ψ ∘ u`. -/
def P1jcUnif.pf {Y : Type} (u : Y → S2) (Θ : Y → E2 →L[ℝ] E2) (z : Y) : E2 →L[ℝ] E2 :=
  (p1jcD U.ψ (u z)).comp (Θ z)

lemma p1kz_frame {v b : S2 → S2} {A : S2 → E2 →L[ℝ] E2} (h : ContMDiff 𝐈 𝐈 ∞ v)
    (hA : ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y => p1wiHat (b y) (v y) (A y)) :
    ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞
      fun y => p1wiHat (b y) (U.ψ (v y)) ((p1jcD U.ψ (v y)).comp (A y)) :=
  (((p1kw_hatD_smooth U.ψ).comp h).clm_comp hA).congr fun y =>
    p1wiHat_comp (b y) (v y) (U.ψ (v y)) _ _

/-- **The centre `u` for the pulled back data gives the centre `ψ ∘ u`.** -/
theorem P1jcUnif.cen_push {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    {Θ : twoSpheres.S → E2 →L[ℝ] E2} {χ : OpenPartialHomeomorph S2 E2}
    (h : P1kjCen (U.pullL L) u Θ (U.pc χ)) (hχ : χ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
    (ha : P1kjAff L χ) : P1kjCen L (U.pu u) (U.pf u Θ) χ where
  u_main := U.smooth.comp h.u_main
  u_ghost := U.smooth.comp h.u_ghost
  node := congrArg U.ψ h.node
  frame_main := p1kz_frame U (b := fun y => y) h.u_main h.frame_main
  frame_ghost := p1kz_frame U (b := fun _ => pt 2) h.u_ghost h.frame_ghost
  frame_inj z _ _ k := h.frame_inj z (U.D_inj _ k)
  atlas := hχ
  chart := ⟨(U.pc_source χ _).1 h.chart.1, h.chart.2⟩
  affine := ha
  near_main := h.near_main.mono fun _ k v => (U.pc_dp χ _ _).symm.trans (k v)
  near_ghost := h.near_ghost.mono fun _ k v => (U.pc_dp χ _ _).symm.trans (k v)

/-- **The same for a centre with two nodes.** -/
theorem P1jcUnif.cenC_push {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
    {Θ : chain3.X.S → E2 →L[ℝ] E2} {χ₁ χ₂ : OpenPartialHomeomorph S2 E2}
    (h : P1kjCenC (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂))
    (hχ₁ : χ₁ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) (hχ₂ : χ₂ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
    (ha₁ : P1kjAff L χ₁) (ha₂ : P1kjAff L χ₂) :
    P1kjCenC L (U.pu u) (U.pf u Θ) χ₁ χ₂ where
  smooth i := U.smooth.comp (h.smooth i)
  node₁ := congrArg U.ψ h.node₁
  node₂ := congrArg U.ψ h.node₂
  frame_main := p1kz_frame U (b := fun y => y) (h.smooth 0) h.frame_main
  frame_ghost i hi := p1kz_frame U (b := fun _ => pt 2) (h.smooth i) (h.frame_ghost i hi)
  frame_inj z _ _ k := h.frame_inj z (U.D_inj _ k)
  atlas₁ := hχ₁
  atlas₂ := hχ₂
  chart₁ := ⟨(U.pc_source χ₁ _).1 h.chart₁.1, h.chart₁.2⟩
  chart₂ := ⟨(U.pc_source χ₂ _).1 h.chart₂.1, h.chart₂.2⟩
  affine₁ := ha₁
  affine₂ := ha₂
  near_main := h.near_main.mono fun _ k v => (U.pc_dp χ₁ _ _).symm.trans (k v)
  near_mid₁ := h.near_mid₁.mono fun _ k v => (U.pc_dp χ₁ _ _).symm.trans (k v)
  near_mid₂ := h.near_mid₂.mono fun _ k v => (U.pc_dp χ₂ _ _).symm.trans (k v)
  near_end := h.near_end.mono fun _ k v => (U.pc_dp χ₂ _ _).symm.trans (k v)

/-! ## 3. The objects -/

/-- `ψ ∘ exp'_u(Θη) = exp_{ψu}(dψ Θη)`. -/
lemma p1kz_M (L : LocalAddition E2 S2) (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2)
    (η : Section E2 twoSpheres) : (fun z => U.ψ (p1kjM (U.pullL L) u Θ η z)) =
      p1kjM L (U.pu u) (U.pf u Θ) η := funext fun _ => U.pullL_ex L _ _

lemma p1kz_MC (L : LocalAddition E2 S2) (u : chain3.X.S → S2) (Θ : chain3.X.S → E2 →L[ℝ] E2)
    (η : Section E2 chain3.X) : (fun z => U.ψ (p1kjMC (U.pullL L) u Θ η z)) =
      p1kjMC L (U.pu u) (U.pf u Θ) η := funext fun _ => U.pullL_ex L _ _

/-- The map of `ψ ∘ α` for a stable map `α` with a given domain and map. -/
lemma p1kz_push_u {α : StableMap omS2 3 3 p1zfd} {D : NodalSurface 3} {f g : D.S → S2}
    (h : α.dom = D) (h' : HEq α.u f) (e : (fun z => U.ψ (f z)) = g) :
    (p1hqPush U hJ α).dom = D ∧ HEq (p1hqPush U hJ α).u g := by
  subst h e
  obtain rfl := eq_of_heq h'
  exact ⟨rfl, HEq.rfl⟩

lemma P1kjObjN.push {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    {Θ : twoSpheres.S → E2 →L[ℝ] E2} {χ : OpenPartialHomeomorph S2 E2} {lab : Fin 3} {a : ℂ}
    {η : Section E2 twoSpheres} {α : StableMap omS2 3 3 p1zfd}
    (h : P1kjObjN (U.pullL L) u Θ (U.pc χ) lab a η α) :
    P1kjObjN L (U.pu u) (U.pf u Θ) χ lab a η (p1hqPush U hJ α) := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 h0
    exact p1kz_push_u U hJ h1 h2 (p1kz_M U L u Θ η)
  · obtain ⟨ha, h1, h2⟩ := h.2 h0
    refine ⟨ha, p1kz_push_u U hJ h1 h2 (funext fun x => ?_)⟩
    exact (U.pc_gl χ _ a _ _).trans (by rw [p1kz_M])

lemma P1kjObjT.push {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    {Θ : twoSpheres.S → E2 →L[ℝ] E2} {χ : OpenPartialHomeomorph S2 E2} {l κ a : ℂ}
    {η : Section E2 twoSpheres} {α : StableMap omS2 3 3 p1zfd}
    (h : P1kjObjT (U.pullL L) u Θ (U.pc χ) l κ a η α) :
    P1kjObjT L (U.pu u) (U.pf u Θ) χ l κ a η (p1hqPush U hJ α) := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨hl, h1, h2⟩ := h.1 h0
    exact ⟨hl, p1kz_push_u U hJ h1 h2 (p1kz_M U L u Θ η)⟩
  · obtain ⟨ha, hl, h1, h2⟩ := h.2 h0
    refine ⟨ha, hl, p1kz_push_u U hJ h1 h2 (funext fun x => ?_)⟩
    exact (U.pc_gl χ _ a _ _).trans (by rw [p1kz_M])

lemma P1kjObjC.push {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
    {Θ : chain3.X.S → E2 →L[ℝ] E2} {χ₁ χ₂ : OpenPartialHomeomorph S2 E2}
    {lab : Equiv.Perm (Fin 3)} {a₁ a₂ : ℂ} {η : Section E2 chain3.X}
    {α : StableMap omS2 3 3 p1zfd}
    (h : P1kjObjC (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) lab a₁ a₂ η α) :
    P1kjObjC L (U.pu u) (U.pf u Θ) χ₁ χ₂ lab a₁ a₂ η (p1hqPush U hJ α) := by
  obtain ⟨h00, h10, h01, h11⟩ := h
  refine ⟨fun a1 a2 => ?_, fun a1 a2 => ?_, fun a2 a1 => ?_, fun a1 a2 => ?_⟩
  · obtain ⟨h1, h2⟩ := h00 a1 a2
    exact p1kz_push_u U hJ h1 h2 (p1kz_MC U L u Θ η)
  · obtain ⟨ha, h1, h2⟩ := h10 a1 a2
    exact ⟨ha, p1kz_push_u U hJ h1 h2 (by rw [← p1kz_MC, p1kyJ_gl10]; rfl)⟩
  · obtain ⟨ha, h1, h2⟩ := h01 a2 a1
    exact ⟨ha, p1kz_push_u U hJ h1 h2 (by rw [← p1kz_MC, p1kyJ_gl01]; rfl)⟩
  · obtain ⟨ha, ha', h1, h2⟩ := h11 a1 a2
    exact ⟨ha, ha', p1kz_push_u U hJ h1 h2 (by rw [← p1kz_MC, p1kyJ_gl11]; rfl)⟩

/-! ## 4. The image of a bundle chart is the memoir's bundle chart for `J` -/

variable (Q) in
/-- **The image of the bundle chart `Y` is the memoir's bundle chart for `J` at the smooth map
`ψ ∘ u` on `S²`**, with the local addition `L` and the trivialisation `T` for `J`: `Y` is the chart
for the pulled back data, its objects `ψ ∘ α` are the maps `L(ψu, dψ η)`, and in the image the
vector `ξ` represents the forms `T(ψu, dψ η) ∘ (dψ ∘ ξ)`. -/
def P1kzRepS {L : LocalAddition E2 S2} (T : P1kwTrJ J L) (u : P1hsSm) (r : ℝ)
    (Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ) : Prop :=
  ∃ (R : ℝ) (hR : 0 < R) (hr : 0 < r)
    (τ : p1ggcO (p1hiCen u).C.W r → (p1hiFam (Q := Q) (.sm u R hR)).O) (hτ : Injective τ),
    Y = ⟨_, p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ⟩ ∧
    (∃ g, (p1ggcPoly (p1hiCen u).C.W hr).IsScDiffeoOn (p1hiFam (Q := Q) (.sm u R hR)).P τ g univ
      (τ '' univ)) ∧
    (∀ q : p1ggcO (p1hiCen u).C.W r,
      (p1hqPush U hJ ((p1hiFam (Q := Q) (.sm u R hR)).obj (τ q)).1).dom = sphere3 ∧
      HEq (p1hqPush U hJ ((p1hiFam (Q := Q) (.sm u R hR)).obj (τ q)).1).u
        (fun y : S2 => L.ex ⟨U.ψ (u.1 y), p1jcD U.ψ (u.1 y)
          (p1g20Sec (p1hiCen u).C q.down.1 y)⟩)) ∧
    ∀ (k : (p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.K)
      (ζ : Form E2 (((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.push U hJ).ob
        ((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.p k)).dom),
      ((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.push U hJ).Rep k ζ ↔
        P1kwModJ U T (p1hiCen u).C (p1olbP (p1hiCen u).C.W (p1olbFb (p1hiCen u).C) r k).down.1
          (p1olbCo k) (((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.push U hJ).ob
            ((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.p k)) ζ

theorem P1kwChartS.toJ {L : LocalAddition E2 S2} (T : P1kwTrJ J L) (u : P1hsSm) {r : ℝ}
    {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ} (h : P1kwChartS (B := B) Q (T.pull U) u r Y) :
    P1kzRepS Q U hJ T u r Y := by
  obtain ⟨R, hR, hr, τ, hτ, e, hd, H⟩ := h
  exact ⟨R, hR, hr, τ, hτ, e, hd, fun q => p1kz_push_u U hJ (H q).1 (H q).2
    (funext fun y => U.pullL_ex L _ _), p1kwS_push U hJ T u hR hr τ hτ⟩

variable (Q) in
/-- **The image of the bundle chart `Y` is the memoir's bundle chart for `J` at the smooth map
`ψ ∘ u` with one node** (type `N`), with the local addition `L`, the frame `dψ ∘ Θ`, the chart `χ`
at the nodal value and the trivialisation `Γ = X` for `J`. -/
def P1kzRepN {D : P1hfDat} (h : P1hiNok B D) (hc : P1hiNc B D.r) (X : P1kwGJ J)
    (L : LocalAddition E2 S2) (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2)
    (χ : OpenPartialHomeomorph S2 E2)
    (y₀ : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)) 0) (S r s : ℝ)
    (Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ) : Prop :=
  ∃ (hq : Q.QN D) (hr : 0 < r) (hs : 0 < s) (hle : r ≤ D.r)
    (τ : p1kjON B (D.cut hr hs) → (p1hiFam (Q := Q) (.N D h hc hq)).O) (hτ : Injective τ),
    Y = ⟨_, p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ hτ⟩ ∧
    (∃ g, (p1kjPN B (D.cut hr hs)).IsScDiffeoOn (p1hiFam (Q := Q) (.N D h hc hq)).P τ g univ
      (τ '' univ)) ∧
    (∀ q : p1kjON B (D.cut hr hs), P1kjObjN L (U.pu u) (U.pf u Θ) χ D.lab q.down.1.1 (p1kjEN B q)
      (p1hqPush U hJ ((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ q)).1)) ∧
    ∀ (k : (p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ hτ).toB.K)
      (ζ : Form E2 (((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ
        hτ).toB.push U hJ).ob ((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ
          hτ).toB.p k)).dom),
      ((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ hτ).toB.push U hJ).Rep
        k ζ ↔
      P1kwRpJ U B.CN (p1nb_isStdNeck B.CN) (p1nb_dense B.CN) X D.A χ y₀ S (p1ncLN D.lab)
        (p1bgP (p1kwΦ B) k).down.1.1
        (p1kjM L (U.pu u) (U.pf u Θ) (p1kjEN B (p1bgP (p1kwΦ B) k))) (p1bz8Vec k).1.down
        (((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ hτ).toB.push U
          hJ).ob ((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ hτ).toB.p
            k)) ζ

theorem P1kwChartN.toJ {D : P1hfDat} {h : P1hiNok B D} {hc : P1hiNc B D.r} {X : P1kwGJ J}
    {L : LocalAddition E2 S2} {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2}
    {χ : OpenPartialHomeomorph S2 E2}
    {y₀ : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)) 0} {S r s : ℝ}
    {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ} (hs2 : s ≤ 1 / 2)
    (k : P1kwChartN Q h hc (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S r s Y) :
    P1kzRepN Q U hJ h hc X L u Θ χ y₀ S r s Y := by
  obtain ⟨hq, hr, hs, hle, τ, hτ, e, hd, H⟩ := k
  exact ⟨hq, hr, hs, hle, τ, hτ, e, hd, fun q => (H q).push U hJ,
    p1kwN_push U hJ h hc hq X L u Θ χ y₀ S hr hs hle hs2 τ hτ⟩

variable (Q) in
/-- **The image of the bundle chart `Y` is the memoir's bundle chart for `J` at the smooth map
`ψ ∘ u` with the three marked points on the ghost sphere** (type `T`), with the modulus
`κ₀ + λ`. -/
def P1kzRepT {D : P1hgDat} (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (X : P1kwGJ J)
    (L : LocalAddition E2 S2) (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2)
    (χ : OpenPartialHomeomorph S2 E2) (y₀ : (ntEuSc B.CT) 0) (S t r s : ℝ)
    (Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ) : Prop :=
  ∃ (hq : Q.QT D) (ht : 0 < t) (hr : 0 < r) (hs : 0 < s) (hlt : t ≤ D.t) (hle : r ≤ D.r)
    (τ : p1kxOU B (D.cut ht hr hs) → (p1hiFam (Q := Q) (.T D h hc hq)).O) (hτ : Injective τ),
    Y = ⟨_, p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) (p1nbIncl B.CT B.T_hle y₀) S ht hr
      hs hlt hle τ hτ⟩ ∧
    (∃ g, (p1kjPT B (D.cut ht hr hs)).IsScDiffeoOn (p1hiFam (Q := Q) (.T D h hc hq)).P τ g univ
      (τ '' univ)) ∧
    (∀ q : p1kxOU B (D.cut ht hr hs), P1kjObjT L (U.pu u) (U.pf u Θ) χ D.l (D.κ₀ + q.down.1.1.1)
      (p1kjJT B q) (p1kjET B q) (p1hqPush U hJ ((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ q)).1)) ∧
    ∀ (k : (p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) (p1nbIncl B.CT B.T_hle y₀) S ht hr
        hs hlt hle τ hτ).toB.K)
      (ζ : Form E2 (((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) (p1nbIncl B.CT B.T_hle y₀)
        S ht hr hs hlt hle τ hτ).toB.push U hJ).ob ((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ
          (U.pc χ) (p1nbIncl B.CT B.T_hle y₀) S ht hr hs hlt hle τ hτ).toB.p k)).dom),
      ((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) (p1nbIncl B.CT B.T_hle y₀) S ht hr hs
        hlt hle τ hτ).toB.push U hJ).Rep k ζ ↔
      P1kxRpJ U B.CT (p1nb_isStdNeck B.CT) (p1nb_dense B.CT) X D.A χ (p1nbIncl B.CT B.T_hle y₀) S
        (p1kbZ D.l (D.κ₀ + (p1bgP (p1bcTFam B.CT) k).down.1.1.1))
        (p1kbQ (p1kjJT B (p1bgP (p1bcTFam B.CT) k)) D.l
          (D.κ₀ + (p1bgP (p1bcTFam B.CT) k).down.1.1.1))
        (p1kjJT B (p1bgP (p1bcTFam B.CT) k))
        (p1kjM L (U.pu u) (U.pf u Θ) (p1kjET B (p1bgP (p1bcTFam B.CT) k))) (p1bz8Vec k).1.down
        (((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) (p1nbIncl B.CT B.T_hle y₀) S ht hr hs
          hlt hle τ hτ).toB.push U hJ).ob ((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ)
            (p1nbIncl B.CT B.T_hle y₀) S ht hr hs hlt hle τ hτ).toB.p k)) ζ

theorem P1kxChartT.toJ {D : P1hgDat} {h : P1hiTok B D} {hc : P1hiTc B D.r D.t} {X : P1kwGJ J}
    {L : LocalAddition E2 S2} {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2}
    {χ : OpenPartialHomeomorph S2 E2} {y₀ : (ntEuSc B.CT) 0} {S t r s : ℝ}
    {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (k : P1kxChartT Q h hc (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S t r s Y) :
    P1kzRepT Q U hJ h hc X L u Θ χ y₀ S t r s Y := by
  obtain ⟨hq, ht, hr, hs, hlt, hle, τ, hτ, e, hd, H⟩ := k
  exact ⟨hq, ht, hr, hs, hlt, hle, τ, hτ, e, hd, fun q => (H q).push U hJ,
    p1kxT_push U hJ h hc hq X L u Θ χ _ S ht hr hs hlt hle τ hτ⟩

variable (Q) in
/-- **The image of the bundle chart `Y` is the memoir's bundle chart for `J` at the smooth map
`ψ ∘ u` with two nodes** (type `C`), with the charts `χ₁`, `χ₂` at the nodal values. -/
def P1kzRepC {D : P1hhDat} (h : P1hhOK B.CC D) (hc : P1hiCc B D.r) (X : P1kwGJ J)
    (L : LocalAddition E2 S2) (u : chain3.X.S → S2) (Θ : chain3.X.S → E2 →L[ℝ] E2)
    (χ₁ χ₂ : OpenPartialHomeomorph S2 E2) (y₀ : (ntEuSc B.CC) 0) (S₁ S₂ r s : ℝ)
    (Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ) : Prop :=
  ∃ (hl : ∃ m, D.lab = p1cdTau m) (hq : Q.QC D) (hr : 0 < r) (hs : 0 < s) (hle : r ≤ D.r)
    (τ : p1kjOC B (D.cut hr hs) → (p1hiFam (Q := Q) (.C D h hl hc hq)).O) (hτ : Injective τ),
    Y = ⟨_, p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ hr hs hle τ
      hτ⟩ ∧
    (∃ g, (p1kyPT B (D.cut hr hs)).IsScDiffeoOn (p1hiFam (Q := Q) (.C D h hl hc hq)).P τ g univ
      (τ '' univ)) ∧
    (∀ q : p1kjOC B (D.cut hr hs), P1kjObjC L (U.pu u) (U.pf u Θ) χ₁ χ₂ D.lab q.down.1.1.1
      q.down.1.1.2 (p1kjEC B q)
        (p1hqPush U hJ ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ q)).1)) ∧
    ∀ (k : (p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ hr hs hle τ
        hτ).toB.K)
      (ζ : Form E2 (((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ hr
        hs hle τ hτ).toB.push U hJ).ob ((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁)
          (U.pc χ₂) y₀ S₁ S₂ hr hs hle τ hτ).toB.p k)).dom),
      ((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ hr hs hle τ
        hτ).toB.push U hJ).Rep k ζ ↔
      P1kyRpJ U B.CC B.C_hσ B.C_h1 X D.A D.lab χ₁ χ₂ y₀ S₁ S₂
        (p1bgP (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)) k).down.1.1
        (p1kjMC L (U.pu u) (U.pf u Θ)
          (p1kjEC B (p1bgP (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)) k))) (p1bz8Vec k).1.down
        (((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ hr hs hle τ
          hτ).toB.push U hJ).ob ((p1kyBd h hl hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂)
            y₀ S₁ S₂ hr hs hle τ hτ).toB.p k)) ζ

theorem P1kyChartC.toJ {D : P1hhDat} {h : P1hhOK B.CC D} {hc : P1hiCc B D.r} {X : P1kwGJ J}
    {L : LocalAddition E2 S2} {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
    {χ₁ χ₂ : OpenPartialHomeomorph S2 E2} {y₀ : (ntEuSc B.CC) 0} {S₁ S₂ r s : ℝ}
    {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (k : P1kyChartC Q h hc (X.pull U) (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ r s Y) :
    P1kzRepC Q U hJ h hc X L u Θ χ₁ χ₂ y₀ S₁ S₂ r s Y := by
  obtain ⟨hl, hq, hr, hs, hle, τ, hτ, e, hd, H⟩ := k
  exact ⟨hl, hq, hr, hs, hle, τ, hτ, e, hd, fun q => (H q).push U hJ,
    p1kyC_push U hJ h hl hc hq X L u Θ χ₁ χ₂ y₀ S₁ S₂ hr hs hle τ hτ⟩

end GWMemoir
