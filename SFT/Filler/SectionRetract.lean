import SFT.Filler.SectionInverse
import SFT.Building.GluedValues
import SFT.Building.ChartData

/-!
# The change between the sections and the maps after gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 7.4, 8.3 and 11.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorems 3.20 and 3.28.

`x = (r, a, ξ)` is an element of the space `Src` of the gluing parameters and the sections `ξ = (n, h)`, and `(r, a, ũ)` one of the space `GSp`.

* `toG`: `F(r, a, ξ) = τ(r, a, Θ(coS ξ))`; `ofG`: `G(r, a, ũ) = (r, a, liS(Θ⁻ ũ))`.
* **`isScSmooth_toG`**, **`isScSmooth_ofG`**: they are sc-smooth, `F` on the relatively open set `domF` of `{r ≥ 0}`, `G` on the open set `domG`. `toG_cen`, `ofG_cen`: the centres correspond.
* **`eventually_ofG_toG`**: `G(F(x)) = x` near the centre in the splicing core.
* **`eventually_toG_ofG`**: near the centre, for `w` in the image of the retraction `P`, `G(w)` lies in the splicing core and `F(G(w)) = w`.
* **`eventually_tgt_toG`**: `F(x)` lies in the domain and in the image of the retraction `P`.
* **`eventually_con_toG`**: the constraints and the levels at the anchors of `F(x)` are the linear conditions `conMap ξ = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff HalfP HalfN)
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
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F} [inst : Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} {D : ParField 𝔅 S v₀}
  {Λ : PairLink D} {d : ℕ} {c : F ≃L[ℝ] RN d} {𝒜 : Ambient J (emC L)} {h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u}
  {β : ℝ → ℝ} (hβ : IsCutoff β)


local notation "pl[" 𝔅 ", " q ", " p "]" => NodedSurface.polar (NodedSurface.sigma _) (BuildingDisks.chart 𝔅 (pairPt q)) p



/-! ## 1. Preliminaries -/

lemma continuousAt_of_isScSmooth {G H : ScBanach} {U : Set (G 0)} (hU : IsOpen U) {f : G 0 → H 0} (hf : IsScSmooth (E := G) (F := H) U f) {x : G 0} (hx : x ∈ U) : ContinuousAt f x :=
  ((hf 1).isSc0.continuousOn_base _ hx).continuousAt (hU.mem_nhds hx)

lemma abs_close {a b c : ℝ} (h1 : |a - c| < 1 / 2) (h2 : |b - c| < 1 / 2) : |a - b| < 1 := by
  rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith

/-- The plumbing parameters are determined by the gluing parameters of the pairs. -/
lemma gluePar_congr {x x' : (GSp δ hB N) 0} (e : ∀ j, pairGl x' j = pairGl x j) : gluePar x' = gluePar x := by
  funext c
  refine Subtype.ext (funext fun p => ?_)
  simp only [gluePar, glPar_congr e]

section Center

/-- The centre `(0, 0, ũ₀)`. -/
def ctr (v₀ : (ZSp δ hB N) 0) : (GSp δ hB N) 0 := (0, 0, v₀)

lemma ctr_mem_glueDom : ctr v₀ ∈ glueDom hB := mem_glueDom_zero (fun e => by change ‖(0 : ℂ)‖ < _; rw [norm_zero]; norm_num) v₀

/-- **Near the centre the necks are long.** -/
theorem eventually_long (N₀ : ℝ) : ∀ᶠ w in 𝓝 (ctr v₀), ∀ j, pairGl w j ≠ 0 → N₀ < glLength (pairGl w j) / 2 := by
  have : Fintype I := Fintype.ofFinite I
  have h1 : ∀ j : Pr B, ∀ᶠ w in 𝓝 (ctr v₀), ‖pairGl w j‖ < stepRad N₀ := fun j => by
    have h2 : Tendsto (fun w : (GSp δ hB N) 0 => pairGl w j) (𝓝 (ctr v₀)) (𝓝 0) := by
      refine (tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 h𝒰 => ?_
      have h3 := (GlueTendsto.of_tendsto (δ := δ) (hB := hB) (𝒰 := 𝒰) (x := fun w => w) h𝒰).glPar ctr_mem_glueDom s(pairPt (j, false), pairPt (j, true))
      rw [show SFT.glPar (ctr v₀) s(pairPt (B := B) (j, false), pairPt (j, true)) = 0 from BuildingFamily.glPar_zero v₀ _] at h3
      exact h3.congr fun w => (pairGl_eq w j).symm
    have h3 := h2.norm
    rw [norm_zero] at h3
    exact h3.eventually_lt_const (stepRad_pos N₀)
  filter_upwards [eventually_all.2 h1] with w hw j hj using lt_half_glLength hj (hw j)

/-- Near the centre the maps are near `u`. -/
theorem eventually_near (h₀ : IsCenter 𝔅 L v₀) (𝒜 : Ambient J (emC L)) {r : ℝ} (hr : 0 < r) : ∀ᶠ v in 𝓝 v₀, ∀ y ∉ B.punct, ‖crdN N (mapOf δ 𝔅 L hB v y).2 - emC L (B.u y)‖ < r := by
  have h2 : IsOpen {q : RN N × RN N | ‖crdN N q.2 - crdN N q.1‖ < r} := isOpen_lt (by fun_prop) continuous_const
  have : T2Space Q := T2Space.of_injective_continuous 𝒜.emb.injective 𝒜.emb.contMDiff.continuous
  filter_upwards [eventually_pair (𝔅 := 𝔅) (L := L) h2 (fun q => by simpa using hr) (v₀ := v₀) (fun y hy => by rw [h₀.1 y hy]; exact mem_range_self _)] with v h4 y hy
  have h7 := h4 y hy
  rw [emC_center h₀ hy]; exact h7

end Center

section Smooth

variable {G : ScBanach} {U : Set (G 0)} {ρ : G 0 → Fin B.top → ℝ} {α : G 0 → FloorNode B → ℂ}

/-- The conditions on the elements at the pairs are open. -/
theorem isOpen_dmE (hO : IsOpen U) (hU : IsScDomain G U) (hρ : IsScSmooth (E := G) (F := ScBanach.const (Fin B.top → ℝ)) U ρ)
    (hα : IsScSmooth (E := G) (F := ScBanach.const (FloorNode B → ℂ)) U α) {x : ∀ j, G 0 → El Λ c j} (hx : ∀ j, IsScSmooth (E := G) (F := elSc Λ c j) U (x j)) :
    IsOpen {g | g ∈ U ∧ ∀ j, x j g ∈ dmE Λ c (ρ g) (α g) j} := by
  have h1 : ∀ j, IsOpen (U ∩ {g | x j g ∈ dmE Λ c (ρ g) (α g) j}) := by
    rintro (z | e)
    · exact ((isScSmooth_coreIn Λ c z hU hρ (hx (.inl z)) 1).isSc0.continuousOn_base).isOpen_inter_preimage hO (isOpen_coreSmall _ _)
    · have h2 : ContinuousOn (fun g => ‖α g e‖) U := ((continuous_apply e).comp_continuousOn (hα 1).isSc0.continuousOn_base).norm
      exact h2.isOpen_inter_preimage hO isOpen_Iio
  have h2 : {g | g ∈ U ∧ ∀ j, x j g ∈ dmE Λ c (ρ g) (α g) j} = U ∩ ⋂ j, (U ∩ {g | x j g ∈ dmE Λ c (ρ g) (α g) j}) := by
    ext g; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨h.1, fun j => ⟨h.1, h.2 j⟩⟩, fun h => ⟨h.1, fun j => (h.2 j).2⟩⟩
  rw [h2]
  exact hO.inter (isOpen_iInter_of_finite h1)

namespace SecSplice

variable (T : SecSplice Λ c 𝒜 h) {f : G 0 → (SecSp 𝒜 h) 0}

/-- The readings are sc-smooth. -/
lemma smooth_rd_comp (hU : IsScDomain G U) (hf : IsScSmooth (E := G) (F := SecSp 𝒜 h) U f) (j : Pr B) : IsScSmooth (E := G) (F := elSc Λ c j) U fun g => T.rd j (f g) :=
  IsScSmooth.comp hU (isScDomain_univ _) (T.smooth_rd j) hf (mapsTo_univ _ _)

variable (hU : IsScDomain G U) (hρ : IsScSmooth (E := G) (F := ScBanach.const (Fin B.top → ℝ)) U ρ) (hα : IsScSmooth (E := G) (F := ScBanach.const (FloorNode B → ℂ)) U α)
  (hf : IsScSmooth (E := G) (F := SecSp 𝒜 h) U f) (hd : ∀ g ∈ U, ∀ j, T.rd j (f g) ∈ dmE Λ c (ρ g) (α g) j)
include hU hρ hα hf hd

theorem isScSmooth_coS : IsScSmooth (E := G) (F := SecSp 𝒜 h) U fun g => T.coS hβ (ρ g) (α g) (f g) :=
  T.smooth_md hU (fun j => isScSmooth_coE hβ hU hρ hα (T.smooth_rd_comp hU hf j) fun g hg => hd g hg j) hf

theorem isScSmooth_liS : IsScSmooth (E := G) (F := SecSp 𝒜 h) U fun g => T.liS hβ (ρ g) (α g) (f g) :=
  T.smooth_md hU (fun j => isScSmooth_liE hβ hU hρ hα (T.smooth_rd_comp hU hf j) fun g hg => hd g hg j) hf

end SecSplice

end Smooth

/-! ## 2. The maps -/

/-- The space of the gluing parameters `(r, a)` and the sections `(n, h)`. -/
abbrev Src (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) : ScBanach :=
  (ScBanach.const (Fin B.top → ℝ)).prod ((ScBanach.const (FloorNode B → ℂ)).prod (SecSp 𝒜 h))

variable (𝒜 h) in
/-- The partial quadrant `{r ≥ 0}`. -/
def srcQ : Set ((Src 𝒜 h) 0) := {x | ∀ m, 0 ≤ x.1 m}

variable (v₀ 𝒜 h) in
/-- The centre `(0, 0, (n₀, 0))`. -/
def srcCen : (Src 𝒜 h) 0 := (0, 0, SecSp.cen 𝒜 h v₀)

lemma srcCen_mem : srcCen v₀ 𝒜 h ∈ srcQ 𝒜 h := fun _ => le_rfl

lemma isScSmooth_srcR : IsScSmooth (E := Src 𝒜 h) (F := ScBanach.const (Fin B.top → ℝ)) univ fun x => x.1 := (fstSc _ _).isScSmooth (isScDomain_univ _)

lemma isScSmooth_srcX : IsScSmooth (E := Src 𝒜 h) (F := (ScBanach.const (FloorNode B → ℂ)).prod (SecSp 𝒜 h)) univ fun x => x.2 := (sndSc _ _).isScSmooth (isScDomain_univ _)

lemma isScSmooth_srcA : IsScSmooth (E := Src 𝒜 h) (F := ScBanach.const (FloorNode B → ℂ)) univ fun x => x.2.1 :=
  IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) ((fstSc (ScBanach.const (FloorNode B → ℂ)) (SecSp 𝒜 h)).isScSmooth (isScDomain_univ _)) isScSmooth_srcX (mapsTo_univ _ _)

lemma isScSmooth_srcS : IsScSmooth (E := Src 𝒜 h) (F := SecSp 𝒜 h) univ fun x => x.2.2 :=
  IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) ((sndSc (ScBanach.const (FloorNode B → ℂ)) (SecSp 𝒜 h)).isScSmooth (isScDomain_univ _)) isScSmooth_srcX (mapsTo_univ _ _)

namespace SecSplice

variable (M : SecMap D 𝒜 h) (T : SecSplice Λ c 𝒜 h)

/-- `(r, a, Θ(coS ξ))`. -/
def pre (x : (Src 𝒜 h) 0) : (GSp δ hB N) 0 := (x.1, x.2.1, M.fwd (T.coS hβ x.1 x.2.1 x.2.2))

/-- **The map `F`.** -/
def toG (x : (Src 𝒜 h) 0) : (GSp δ hB N) 0 := tau hβ 𝔅 L hB (T.pre hβ M x)

/-- **The map `G`.** -/
def ofG (w : (GSp δ hB N) 0) : (Src 𝒜 h) 0 := (w.1, w.2.1, T.liS hβ w.1 w.2.1 (M.inv w.2.2))

@[simp] lemma toG_r (x : (Src 𝒜 h) 0) : (T.toG hβ M x).1 = x.1 := rfl
@[simp] lemma toG_a (x : (Src 𝒜 h) 0) : (T.toG hβ M x).2.1 = x.2.1 := rfl
@[simp] lemma ofG_r (w : (GSp δ hB N) 0) : (T.ofG hβ M w).1 = w.1 := rfl
@[simp] lemma ofG_a (w : (GSp δ hB N) 0) : (T.ofG hβ M w).2.1 = w.2.1 := rfl

/-- The condition on the readings. -/
def dom₁ : Set ((Src 𝒜 h) 0) := {x | x ∈ univ ∧ ∀ j, T.rd j x.2.2 ∈ dmE Λ c x.1 x.2.1 j}

lemma isOpen_dom₁ : IsOpen T.dom₁ :=
  isOpen_dmE isOpen_univ (isScDomain_univ _) isScSmooth_srcR isScSmooth_srcA fun j => T.smooth_rd_comp (isScDomain_univ _) isScSmooth_srcS j

/-- The condition on the parameters of `coS ξ`. -/
def dom₂ : Set ((Src 𝒜 h) 0) := T.dom₁ ∩ {x | SecSp.par (T.coS hβ x.1 x.2.1 x.2.2) ∈ M.O}

lemma smooth₁ : IsScSmooth (E := Src 𝒜 h) (F := SecSp 𝒜 h) T.dom₁ fun x => T.coS hβ x.1 x.2.1 x.2.2 := by
  have hU := Orbit.isScDomain_of_isOpen (S := Src 𝒜 h) T.isOpen_dom₁
  exact T.isScSmooth_coS hβ hU (isScSmooth_srcR.of_subset hU (subset_univ _)) (isScSmooth_srcA.of_subset hU (subset_univ _)) (isScSmooth_srcS.of_subset hU (subset_univ _)) fun x hx => hx.2

lemma isOpen_dom₂ : IsOpen (T.dom₂ hβ M) :=
  (SecSp.continuous_par.comp_continuousOn ((T.smooth₁ hβ) 1).isSc0.continuousOn_base).isOpen_inter_preimage T.isOpen_dom₁ M.isOpen_O

include M in
lemma isScDomain_parO : IsScDomain (SecSp 𝒜 h) {ξ | SecSp.par ξ ∈ M.O} :=
  Orbit.isScDomain_of_isOpen (M.isOpen_O.preimage SecSp.continuous_par)

/-- `x ↦ (r, a, Θ(coS ξ))` is sc-smooth. -/
theorem smooth₂ : IsScSmooth (E := Src 𝒜 h) (F := GSp δ hB N) (T.dom₂ hβ M) (T.pre hβ M) := by
  have hU := Orbit.isScDomain_of_isOpen (S := Src 𝒜 h) (T.isOpen_dom₂ hβ M)
  refine (isScSmooth_srcR.of_subset hU (subset_univ _)).scPair hU ((isScSmooth_srcA.of_subset hU (subset_univ _)).scPair hU ?_)
  exact IsScSmooth.comp hU (isScDomain_parO M) M.smooth_fwd ((T.smooth₁ hβ).of_subset hU fun x hx => hx.1) fun x hx => hx.2

/-- The open set which cuts out the domain of `F`. -/
def opnF : Set ((Src 𝒜 h) 0) := T.dom₂ hβ M ∩ T.pre hβ M ⁻¹' tauOpen hβ 𝔅 L hB

lemma isOpen_opnF : IsOpen (T.opnF hβ M) := (((T.smooth₂ hβ M) 1).isSc0.continuousOn_base).isOpen_inter_preimage (T.isOpen_dom₂ hβ M) (isOpen_tauOpen hβ 𝔅 L hB)

/-- **The domain of `F`.** -/
def domF : Set ((Src 𝒜 h) 0) := T.opnF hβ M ∩ srcQ 𝒜 h

lemma isPartialQuadrant_srcQ : IsPartialQuadrant (Src 𝒜 h) (srcQ 𝒜 h) :=
  (MPolyfold.isRelOpenInQuadrant_quadrant B.top ((ScBanach.const (FloorNode B → ℂ)).prod (SecSp 𝒜 h))).isPartialQuadrant

theorem isRelOpen_domF : IsRelOpenInQuadrant (Src 𝒜 h) (srcQ 𝒜 h) (T.domF hβ M) := ⟨isPartialQuadrant_srcQ, _, T.isOpen_opnF hβ M, rfl⟩

lemma pre_mem {x : (Src 𝒜 h) 0} (hx : x ∈ T.domF hβ M) : T.pre hβ M x ∈ tauDom hβ 𝔅 L hB := ⟨hx.1.2, hx.2⟩

/-- **`F` is sc-smooth.** -/
theorem isScSmooth_toG : IsScSmooth (E := Src 𝒜 h) (F := GSp δ hB N) (T.domF hβ M) (T.toG hβ M) := by
  have hU := (T.isRelOpen_domF hβ M).isScDomain
  exact IsScSmooth.comp hU (isRelOpen_tauDom hβ 𝔅 L hB).isScDomain (isScSmooth_tau hβ 𝔅 L hB) ((T.smooth₂ hβ M).of_subset hU fun x hx => hx.1.1) fun x hx => T.pre_mem hβ M hx

/-- **The domain of `G`.** -/
def domG : Set ((GSp δ hB N) 0) := {w | w ∈ {w : (GSp δ hB N) 0 | ZSp.par w.2.2 ∈ M.O} ∧ ∀ j, T.rd j (M.inv w.2.2) ∈ dmE Λ c w.1 w.2.1 j}

lemma isOpen_parO : IsOpen {w : (GSp δ hB N) 0 | ZSp.par w.2.2 ∈ M.O} := by
  obtain rfl : inst = hB.fintypeFree := Subsingleton.elim _ _
  let _ := hB.fintypeFree
  exact M.isOpen_O.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))

lemma smooth_inv' {U : Set ((GSp δ hB N) 0)} (hU : IsScDomain (GSp δ hB N) U) (h1 : ∀ w ∈ U, ZSp.par w.2.2 ∈ M.O) : IsScSmooth (E := GSp δ hB N) (F := SecSp 𝒜 h) U fun w => M.inv w.2.2 := by
  refine IsScSmooth.comp hU ?_ M.smooth_inv (isScSmooth_gV.of_subset hU (subset_univ _)) h1
  obtain rfl : inst = hB.fintypeFree := Subsingleton.elim _ _
  let _ := hB.fintypeFree
  exact Neck.isScDomain_famDom M.isOpen_O

theorem isOpen_domG : IsOpen (T.domG M) := by
  have hU := Orbit.isScDomain_of_isOpen (S := GSp δ hB N) (isOpen_parO M)
  exact isOpen_dmE (isOpen_parO M) hU (isScSmooth_gR.of_subset hU (subset_univ _)) (isScSmooth_gA.of_subset hU (subset_univ _)) fun j =>
    T.smooth_rd_comp hU (smooth_inv' M hU fun w hw => hw) j

/-- **`G` is sc-smooth.** -/
theorem isScSmooth_ofG : IsScSmooth (E := GSp δ hB N) (F := Src 𝒜 h) (T.domG M) (T.ofG hβ M) := by
  have hU := Orbit.isScDomain_of_isOpen (S := GSp δ hB N) (T.isOpen_domG M)
  have r1 := isScSmooth_gR.of_subset hU (subset_univ _)
  have r2 := isScSmooth_gA.of_subset hU (subset_univ _)
  exact r1.scPair hU (r2.scPair hU (T.isScSmooth_liS hβ hU r1 r2 (smooth_inv' M hU fun w hw => hw.1) fun w hw => hw.2))

/-! ## 3. The centres -/

lemma rd_cen (ξ : (SecSp 𝒜 h) 0) (j : Pr B) : T.rd j ξ ∈ dmE Λ c (0 : Fin B.top → ℝ) (0 : FloorNode B → ℂ) j := by
  rcases j with z | e
  · exact zero_mem_coreSmall (kε_good Λ c z) (kOrb Λ c z).T_pos _ _
  · change ‖(0 : ℂ)‖ < _; rw [norm_zero]; norm_num

lemma glE_zero (ξ : (SecSp 𝒜 h) 0) (j : Pr B) : glE Λ c (0 : Fin B.top → ℝ) (0 : FloorNode B → ℂ) j (T.rd j ξ) = 0 := by
  rcases j with z | e
  · exact orbitGluing_zero _ _ _
  · rfl

/-- Without gluing `coS` is the identity. -/
theorem coS_zero (ξ : (SecSp 𝒜 h) 0) : T.coS hβ 0 0 ξ = ξ := by
  rw [coS, show (fun j => coE Λ c hβ 0 0 j (T.rd j ξ)) = fun j => T.rd j ξ from funext fun j => coE_zero hβ (fun _ => le_rfl) (T.rd_cen ξ j) (T.glE_zero ξ j)]
  exact T.md_self ξ

/-- Without gluing `liS` is the identity. -/
theorem liS_zero (ξ : (SecSp 𝒜 h) 0) : T.liS hβ 0 0 ξ = ξ := by
  rw [liS, show (fun j => liE Λ c hβ 0 0 j (T.rd j ξ)) = fun j => T.rd j ξ from funext fun j => liE_zero hβ (fun _ => le_rfl) (T.rd_cen ξ j) (T.glE_zero ξ j)]
  exact T.md_self ξ

section Par

variable {ρ : Fin B.top → ℝ} {α : FloorNode B → ℂ} (hρ : ∀ m, 0 ≤ ρ m) {ξ : (SecSp 𝒜 h) 0} (hd : ∀ j, T.rd j ξ ∈ dmE Λ c ρ α j) {z : IfacePair B} (hz : ρ (ifaceIdx hB z) = 0)
include hρ hd hz

lemma par_coS_iface : (SecSp.par (T.coS hβ ρ α ξ)).1 z = (SecSp.par ξ).1 z := by
  have h1 : SecSp.par (T.coS hβ ρ α ξ) = (fun z => (coE Λ c hβ ρ α (.inl z) (T.rd (.inl z) ξ)).1, (SecSp.par ξ).2) := T.par_md _ ξ
  rw [h1, ← T.rd_par z ξ]
  exact congrArg Prod.fst (coE_zero hβ hρ (hd (.inl z)) (by_contra fun h => glE_iface_ne h hz))

lemma par_liS_iface : (SecSp.par (T.liS hβ ρ α ξ)).1 z = (SecSp.par ξ).1 z := by
  have h1 : SecSp.par (T.liS hβ ρ α ξ) = (fun z => (liE Λ c hβ ρ α (.inl z) (T.rd (.inl z) ξ)).1, (SecSp.par ξ).2) := T.par_md _ ξ
  rw [h1, ← T.rd_par z ξ]
  exact congrArg Prod.fst (liE_zero hβ hρ (hd (.inl z)) (by_contra fun h => glE_iface_ne h hz))

end Par

section Cen

variable (h₀ : IsCenter 𝔅 L v₀)
include h₀

theorem pre_cen : T.pre hβ M (srcCen v₀ 𝒜 h) = ctr v₀ := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change M.fwd (T.coS hβ 0 0 (SecSp.cen 𝒜 h v₀)) = v₀
  rw [coS_zero, M.fwd_cen h₀]

/-- **`F` maps the centre to the centre.** -/
theorem toG_cen : T.toG hβ M (srcCen v₀ 𝒜 h) = ctr v₀ := by
  rw [toG, T.pre_cen hβ M h₀]
  exact tau_zero (fun _ => rfl) rfl

omit h₀ in
lemma inv_cen (h₀ : IsCenter 𝔅 L v₀) : M.inv v₀ = SecSp.cen 𝒜 h v₀ := by
  have h1 := M.eventually_left.self_of_nhds
  rwa [M.fwd_cen h₀] at h1

/-- **`G` maps the centre to the centre.** -/
theorem ofG_cen : T.ofG hβ M (ctr v₀) = srcCen v₀ 𝒜 h := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change T.liS hβ 0 0 (M.inv v₀) = _
  rw [liS_zero, inv_cen M h₀]; rfl

theorem cen_mem_domF : srcCen v₀ 𝒜 h ∈ T.domF hβ M := by
  refine ⟨⟨⟨⟨mem_univ _, fun j => T.rd_cen _ j⟩, ?_⟩, ?_⟩, srcCen_mem⟩
  · change SecSp.par (T.coS hβ 0 0 _) ∈ M.O
    rw [coS_zero]; exact M.mem_O
  · change T.pre hβ M _ ∈ tauOpen hβ 𝔅 L hB
    rw [T.pre_cen hβ M h₀]
    exact (mem_tauDom_zero hβ 𝔅 L hB (fun e => by change ‖(0 : ℂ)‖ < _; rw [norm_zero]; norm_num) v₀).1

omit h₀ in
theorem cen_mem_domG : ctr v₀ ∈ T.domG M := ⟨M.mem_O, fun j => T.rd_cen _ j⟩

theorem tendsto_toG : Tendsto (T.toG hβ M) (𝓝[srcQ 𝒜 h] (srcCen v₀ 𝒜 h)) (𝓝 (ctr v₀)) := by
  have h1 := ((T.isScSmooth_toG hβ M) 1).isSc0.continuousOn_base _ (T.cen_mem_domF hβ M h₀)
  have h2 : 𝓝[T.domF hβ M] (srcCen v₀ 𝒜 h) = 𝓝[srcQ 𝒜 h] (srcCen v₀ 𝒜 h) := by
    rw [domF, inter_comm]
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds ((T.isOpen_opnF hβ M).mem_nhds (T.cen_mem_domF hβ M h₀).1))
  have h3 : Tendsto (T.toG hβ M) (𝓝[T.domF hβ M] (srcCen v₀ 𝒜 h)) (𝓝 (T.toG hβ M (srcCen v₀ 𝒜 h))) := h1
  rwa [h2, T.toG_cen hβ M h₀] at h3

theorem tendsto_ofG : Tendsto (T.ofG hβ M) (𝓝 (ctr v₀)) (𝓝 (srcCen v₀ 𝒜 h)) := by
  have h1 := continuousAt_of_isScSmooth (T.isOpen_domG M) (T.isScSmooth_ofG hβ M) (T.cen_mem_domG M)
  have h2 : Tendsto (T.ofG hβ M) (𝓝 (ctr v₀)) (𝓝 (T.ofG hβ M (ctr v₀))) := h1
  rwa [T.ofG_cen hβ M h₀] at h2

omit h₀ in
theorem tendsto_coS : Tendsto (fun x : (Src 𝒜 h) 0 => T.coS hβ x.1 x.2.1 x.2.2) (𝓝 (srcCen v₀ 𝒜 h)) (𝓝 (SecSp.cen 𝒜 h v₀)) := by
  have h1 : ContinuousAt (fun x : (Src 𝒜 h) 0 => T.coS hβ x.1 x.2.1 x.2.2) (srcCen v₀ 𝒜 h) := continuousAt_of_isScSmooth (H := SecSp 𝒜 h) T.isOpen_dom₁ (T.smooth₁ hβ) ⟨mem_univ _, fun j => T.rd_cen _ j⟩
  have h2 : Tendsto (fun x : (Src 𝒜 h) 0 => T.coS hβ x.1 x.2.1 x.2.2) (𝓝 (srcCen v₀ 𝒜 h)) (𝓝 (T.coS hβ 0 0 (SecSp.cen 𝒜 h v₀))) := h1
  rwa [coS_zero] at h2

end Cen

/-! ## 4. `G ∘ F = id` near the centre -/

/-- The conditions of smallness for a section. -/
structure IsSmall (ρ₀ ρ₁ : ℝ) (x : (Src 𝒜 h) 0) : Prop where
  dom : x ∈ T.domF hβ M
  long : ∀ j, glE Λ c x.1 x.2.1 j (T.rd j x.2.2) ≠ 0 → T.s₁ ≤ glLength (glE Λ c x.1 x.2.1 j (T.rd j x.2.2)) / 2 - 1
  small₀ : ∀ y ∉ B.punct, ‖(SecSp.tot D (T.coS hβ x.1 x.2.1 x.2.2) y).2‖ < ρ₀
  small₁ : ∀ y ∉ B.punct, ‖(SecSp.tot D (T.coS hβ x.1 x.2.1 x.2.2) y).2‖ < ρ₁
  rng : M.fwd (T.coS hβ x.1 x.2.1 x.2.2) ∈ tgtSet 𝔅 L hB (range L.emb)

lemma pairGl_toG (x : (Src 𝒜 h) 0) (j : Pr B) : pairGl (T.toG hβ M x) j = glE Λ c x.1 x.2.1 j (T.rd j x.2.2) :=
  (pairGl_tau hβ (x := T.pre hβ M x) j).trans (T.pairGl_coS hβ M x.2.2 j)

variable (h₀ : IsCenter 𝔅 L v₀)
include h₀

/-- Near the centre `{r ≥ 0}` is contained in the domain of `F`. -/
theorem eventually_mem_domF : ∀ᶠ x in 𝓝[srcQ 𝒜 h] (srcCen v₀ 𝒜 h), x ∈ T.domF hβ M := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((T.isOpen_opnF hβ M).mem_nhds (T.cen_mem_domF hβ M h₀).1)] with x a1 a2 using ⟨a2, a1⟩

theorem eventually_isSmall {ρ₀ ρ₁ : ℝ} (h1 : 0 < ρ₀) (h2 : 0 < ρ₁) : ∀ᶠ x in 𝓝[srcQ 𝒜 h] (srcCen v₀ 𝒜 h), T.IsSmall hβ M ρ₀ ρ₁ x := by
  have hc : Tendsto (fun x : (Src 𝒜 h) 0 => T.coS hβ x.1 x.2.1 x.2.2) (𝓝[srcQ 𝒜 h] (srcCen v₀ 𝒜 h)) (𝓝 (SecSp.cen 𝒜 h v₀)) := (T.tendsto_coS hβ).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((T.isOpen_opnF hβ M).mem_nhds (T.cen_mem_domF hβ M h₀).1), hc.eventually (M.eventually_sum h1), hc.eventually (M.eventually_sum h2),
    hc.eventually M.eventually_mem_tgtSet, (T.tendsto_toG hβ M h₀).eventually (eventually_long (T.s₁ + 1))] with x a1 a2 a3 a4 a5 a6
  refine ⟨⟨a2, a1⟩, fun j hj => ?_, a3.2, a4.2, a5⟩
  have := a6 j (by rwa [pairGl_toG])
  rw [pairGl_toG] at this
  linarith

/-- **`G(F(x)) = x`** near the centre in the splicing core. -/
theorem eventually_ofG_toG : ∀ᶠ x in 𝓝[srcQ 𝒜 h] (srcCen v₀ 𝒜 h), (∀ j, crE Λ c hβ x.1 x.2.1 j (T.rd j x.2.2)) → T.ofG hβ M (T.toG hβ M x) = x := by
  obtain ⟨ρ₀, r0, hkv⟩ := T.exists_kv M
  obtain ⟨ρ₁, r1, hle⟩ := M.left_at
  have hc : Continuous fun x : (Src 𝒜 h) 0 => SecSp.par x.2.2 := SecSp.continuous_par.comp (continuous_snd.comp continuous_snd)
  have hc1 : ∀ z, Continuous fun x : (Src 𝒜 h) 0 => ((SecSp.par x.2.2).1 z).2.2.1 := fun z => continuous_fst.comp (continuous_snd.comp (continuous_snd.comp ((continuous_apply z).comp (continuous_fst.comp hc))))
  have hc2 : ∀ z, Continuous fun x : (Src 𝒜 h) 0 => ((SecSp.par x.2.2).1 z).2.2.2 := fun z => continuous_snd.comp (continuous_snd.comp (continuous_snd.comp ((continuous_apply z).comp (continuous_fst.comp hc))))
  have hn : ∀ᶠ x in 𝓝 (srcCen v₀ 𝒜 h), ∀ z, |((SecSp.par x.2.2).1 z).2.2.1 - ((ZSp.par v₀).1 z).2.2.1| < 1 / 2 ∧ |((SecSp.par x.2.2).1 z).2.2.2 - ((ZSp.par v₀).1 z).2.2.2| < 1 / 2 := by
    refine eventually_all.2 fun z => ?_
    have e1 := (((hc1 z).tendsto (srcCen v₀ 𝒜 h)).sub_const ((ZSp.par v₀).1 z).2.2.1).abs
    have e2 := (((hc2 z).tendsto (srcCen v₀ 𝒜 h)).sub_const ((ZSp.par v₀).1 z).2.2.2).abs
    refine (e1.eventually_lt_const ?_).and (e2.eventually_lt_const ?_)
    · change |((ZSp.par v₀).1 z).2.2.1 - _| < _; rw [sub_self, abs_zero]; norm_num
    · change |((ZSp.par v₀).1 z).2.2.2 - _| < _; rw [sub_self, abs_zero]; norm_num
  have ht := T.tendsto_toG hβ M h₀
  filter_upwards [T.eventually_isSmall hβ M h₀ r0 r1, ht.eventually ((T.isOpen_domG M).mem_nhds (T.cen_mem_domG M)), mem_nhdsWithin_of_mem_nhds hn, ((T.tendsto_ofG hβ M h₀).comp ht).eventually hn]
    with x a1 a2 a3 a4 hcr
  refine Prod.ext rfl (Prod.ext rfl ?_)
  refine T.liS_inv_tau hβ M hkv hle (T.pre_mem hβ M a1.dom) a1.dom.1.1.1.2 a1.long a1.dom.1.1.2 a1.small₀ a1.small₁ a2.1 hcr a2.2 fun z => ⟨?_, ?_⟩
  · exact abs_close (a4 z).1 (a3 z).1
  · exact abs_close (a4 z).2 (a3 z).2

/-! ## 5. `F ∘ G = id` near the centre -/

omit h₀ in
/-- The glued map of `F(x)` has values in `ℝ × Q`. -/
theorem glueAt_toG_mem {ρ₀ ρ₁ : ℝ} (hkv : ∀ ξ, SecSp.par ξ ∈ M.O → ∀ j b, ∀ p : ℝ × ℝ, T.s₁ ≤ p.1 → ‖(SecSp.tot D ξ pl[𝔅, (j, b), p]).2‖ < ρ₀ →
    c.symm (hlf Λ c j b (T.rd j ξ) p).2 ∈ (Λ.ch j).target ∧ mapOf δ 𝔅 L hB (M.fwd ξ) pl[𝔅, (j, b), p] = kv Λ c j (hlf Λ c j b (T.rd j ξ) p))
    {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (Src 𝒜 h) 0} (hx : T.IsSmall hβ M ρ₀ ρ₁ x) {q : (NodedSurface.sigma Y).S}
    (hq : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar (T.toG hβ M x))) (hqp : q ∉ B.punct) : (glueAt β 𝔅 L hk (T.toG hβ M x) q).2 ∈ range L.emb := by
  have hd := T.pre_mem hβ M hx.dom
  have hg := mem_glueDom_of_tauDom hd
  have hq' : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar (T.pre hβ M x)) := by rwa [toG, gluePar_tau hβ] at hq
  rw [toG, glueAt_tau hβ hk hd hq' hqp]
  have g : ∀ j, pairGl (T.pre hβ M x) j = glE Λ c x.1 x.2.1 j (T.rd j x.2.2) := T.pairGl_coS hβ M x.2.2
  have k1 : ∀ j, glE Λ c x.1 x.2.1 j (T.rd j x.2.2) ≠ 0 → ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ glLength (glE Λ c x.1 x.2.1 j (T.rd j x.2.2)) → (tn 𝔅 L β (T.pre hβ M x) j p).2 ∈ range L.emb := fun j h0 p hp hp' => by
    have hs1 := T.one_le
    have hs := hx.long j h0
    rcases le_total p.1 T.s₁ with h1 | h1
    · rw [tn, g, nk_low hβ _ _ _ _ (h1.trans hs)]
      exact hx.rng _ (polar_notMem_punct' 𝔅 _ hp)
    rcases le_total p.1 (glLength (glE Λ c x.1 x.2.1 j (T.rd j x.2.2)) - T.s₁) with h2 | h2
    · exact (T.tn_coS hβ M hd.2 hkv hx.dom.1.1.2 hx.small₀ (hx.dom.1.1.1.2 j) h0 h1 h2) ▸ kv_mem j _
    · obtain ⟨p', rfl⟩ : ∃ p' : ℝ × ℝ, p = (glLength (glE Λ c x.1 x.2.1 j (T.rd j x.2.2)) - p'.1, glTwist (glE Λ c x.1 x.2.1 j (T.rd j x.2.2)) - p'.2) :=
        ⟨(glLength (glE Λ c x.1 x.2.1 j (T.rd j x.2.2)) - p.1, glTwist (glE Λ c x.1 x.2.1 j (T.rd j x.2.2)) - p.2), by simp⟩
      simp only at h2 hp'
      rw [tn, g, nk_up hβ _ _ _ _ (by linarith)]
      exact hx.rng _ (polar_notMem_punct' 𝔅 _ (by linarith))
  rcases dom_cases hg hq' with h1 | ⟨j, b, p, h0, hp, hp', rfl⟩
  · rw [glueAt_off hβ hk hg h1 hqp]
    exact hx.rng q hqp
  · have e1 := glueAt_pair hβ (L := L) hk hg h0 hp hp'
    rw [g] at h0 hp' e1
    cases b
    · rw [e1.1]; exact k1 j h0 p hp hp'.le
    · rw [e1.2]; exact k1 j h0 (_, _) (sub_nonneg.2 hp'.le) (sub_le_self _ hp)

variable (R : TargetProj L)

/-- **`F(x)` lies in the domain and in the image of the retraction `P`.** -/
theorem eventually_tgt_toG : ∀ᶠ x in 𝓝[srcQ 𝒜 h] (srcCen v₀ 𝒜 h), T.toG hβ M x ∈ tgtDom hβ 𝔅 R hB ∧ tgt hβ 𝔅 R hB (T.toG hβ M x) = T.toG hβ M x := by
  obtain ⟨ρ₀, r0, hkv⟩ := T.exists_kv M
  have hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j := fun _ => SmallDiskStructure.agreesOn_j
  have h1 := eventually_tgtDom (hβ := hβ) (R := R) (𝔅 := 𝔅) (v := v₀) (fun y hy => by rw [h₀.1 y hy]; exact mem_range_self _) (𝒰 := univ) univ_mem
  filter_upwards [T.eventually_isSmall hβ M h₀ r0 one_pos, (T.tendsto_toG hβ M h₀).eventually h1] with x a1 a2
  have h2 := (a2 a1.dom.2).1
  exact ⟨h2, (tgt_eq_iff hk h2.1).2 ⟨tau_tau (T.pre_mem hβ M a1.dom), fun q hq hqp => T.glueAt_toG_mem hβ M hkv hk a1 hq hqp⟩⟩

/-- **`F(G(w)) = w`** near the centre in the image of the retraction `P`, and `G(w)` lies in the splicing core. -/
theorem eventually_toG_ofG : ∀ᶠ w in 𝓝 (ctr v₀), w ∈ tgtDom hβ 𝔅 R hB → tgt hβ 𝔅 R hB w = w →
    (∀ j, crE Λ c hβ w.1 w.2.1 j (T.rd j (T.ofG hβ M w).2.2)) ∧ T.toG hβ M (T.ofG hβ M w) = w := by
  obtain ⟨ρ₀, r0, hkv⟩ := T.exists_kv M
  obtain ⟨r₀, r1, hri⟩ := M.right_at
  have hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j := fun _ => SmallDiskStructure.agreesOn_j
  have hv : Tendsto (fun w : (GSp δ hB N) 0 => w.2.2) (𝓝 (ctr v₀)) (𝓝 v₀) := (continuous_snd.comp continuous_snd).tendsto (ctr v₀)
  have hi : Tendsto (fun w : (GSp δ hB N) 0 => M.inv w.2.2) (𝓝 (ctr v₀)) (𝓝 (SecSp.cen 𝒜 h v₀)) := by
    have h1 := continuousAt_of_isScSmooth (H := SecSp 𝒜 h) (isOpen_parO M) (smooth_inv' M (Orbit.isScDomain_of_isOpen (isOpen_parO M)) fun w hw => hw) (x := ctr v₀) M.mem_O
    have h2 : Tendsto (fun w : (GSp δ hB N) 0 => M.inv w.2.2) (𝓝 (ctr v₀)) (𝓝 (M.inv v₀)) := h1
    rwa [inv_cen M h₀] at h2
  have hG : Tendsto (T.ofG hβ M) (𝓝[{w | ∀ m, 0 ≤ w.1 m}] (ctr v₀)) (𝓝[srcQ 𝒜 h] (srcCen v₀ 𝒜 h)) :=
    tendsto_nhdsWithin_iff.2 ⟨(T.tendsto_ofG hβ M h₀).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with w hw; exact hw⟩
  have e1 := hG.eventually (T.eventually_isSmall hβ M h₀ r0 one_pos)
  have e2 := hG.eventually ((T.tendsto_toG hβ M h₀).eventually ((isOpen_nearPar v₀).mem_nhds (mem_nearPar v₀ rfl)))
  filter_upwards [(T.isOpen_domG M).mem_nhds (T.cen_mem_domG M), eventually_long (T.s₁ + 1), hv.eventually (eventually_near h₀ 𝒜 r1), hi.eventually (M.eventually_sum r0),
    eventually_nhdsWithin_iff.1 e1, eventually_nhdsWithin_iff.1 e2, (isOpen_nearPar v₀).mem_nhds (mem_nearPar v₀ rfl)] with w a1 a2 a3 a4 a5 a6 a7 hw ht
  obtain ⟨ρ, α, v⟩ := w
  obtain ⟨t1, t2⟩ := (tgt_eq_iff hk hw.1).1 ht
  have hx : ((ρ, α, v) : (GSp δ hB N) 0) ∈ tauDom hβ 𝔅 L hB := hw.1.1
  have hρ : ∀ m, 0 ≤ ρ m := hx.2
  have ht' : tauV hβ 𝔅 L hB (ρ, α, v) = v := congrArg (fun q : (GSp δ hB N) 0 => q.2.2) t1
  have g1 : ∀ j, pairGl (δ := δ) (hB := hB) (N := N) (ρ, α, v) j = glE Λ c ρ α j (T.rd j (M.inv v)) := T.pairGl_eq_glE (by rw [M.par_inv])
  have hs : ∀ j, glE Λ c ρ α j (T.rd j (M.inv v)) ≠ 0 → T.s₁ ≤ glLength (glE Λ c ρ α j (T.rd j (M.inv v))) / 2 - 1 := fun j hj => by
    have := a2 j (by rwa [g1]); rw [g1] at this; linarith
  have s1 := a5 hρ
  have hd' : ∀ j, T.rd j (T.liS hβ ρ α (M.inv v)) ∈ dmE Λ c ρ α j := s1.dom.1.1.1.2
  refine ⟨fun j => T.crE_liS hβ hρ a1.2 j (hs j) (hd' j), ?_⟩
  have hx' := T.pre_mem hβ M s1.dom
  have g2 : ∀ j, pairGl (T.toG hβ M (T.ofG hβ M (ρ, α, v))) j = pairGl (δ := δ) (hB := hB) (N := N) (ρ, α, v) j := fun j => by
    rw [pairGl_toG, g1]
    change glE Λ c ρ α j (T.rd j (T.liS hβ ρ α (M.inv v))) = _
    rw [liS, glE_rd_md, glE_liE]
  refine eq_of_glueAt_eq_of_near hβ hk a7 (a6 hρ) hx (tau_mem hx') t1 (tau_tau hx') rfl (glPar_congr g2) (fun z hz => ?_) fun q hq hqp => ?_
  · have e1 : (ZSp.par (T.toG hβ M (T.ofG hβ M (ρ, α, v))).2.2).1 z = (ZSp.par v).1 z := by
      have b1 : (ZSp.par (T.toG hβ M (T.ofG hβ M (ρ, α, v))).2.2).1 z = (SecSp.par (T.coS hβ ρ α (T.liS hβ ρ α (M.inv v)))).1 z := by
        refine (congrArg Prod.fst (ifOut_zero (hβ := hβ) (𝔅 := 𝔅) (L := L) (x := T.pre hβ M (T.ofG hβ M (ρ, α, v))) hz)).trans ?_
        exact congrFun (congrArg Prod.fst (M.par_fwd _)) z
      rw [b1, T.par_coS_iface hβ hρ hd' hz, T.par_liS_iface hβ hρ a1.2 hz, M.par_inv]
    unfold angleOf
    ext u
    refine exists_congr fun hf => ?_
    rw [show (ZSp.par (T.toG hβ M (T.ofG hβ M (ρ, α, v))).2.2).1 ⟨(z.1.1, z.1.2), hf⟩ = (ZSp.par v).1 ⟨(z.1.1, z.1.2), hf⟩ from e1]
  · have hq' : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar (T.pre hβ M (T.ofG hβ M (ρ, α, v)))) := by
      rw [show gluePar (T.pre hβ M (T.ofG hβ M (ρ, α, v))) = gluePar (T.toG hβ M (T.ofG hβ M (ρ, α, v))) from (gluePar_tau hβ).symm, gluePar_congr g2]
      exact hq
    exact (glueAt_tau hβ hk hx' hq' hqp).trans (T.glueAt_fwd_inv hβ M hkv hri hk hx ht' t2 a1.1 a3 a1.2 hd' hs s1.dom.1.1.2 s1.small₀ a4.2 hx' hq hqp)

/-! ## 6. The constraints -/

omit h₀ in
/-- Off all discs the section of `coS ξ` is the one of `ξ`, and `F(x)` is `Θ(coS ξ)`. -/
lemma off_discs {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (hy' : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∉ 𝔅.disc z) (x : (Src 𝒜 h) 0) :
    SecSp.val (T.coS hβ x.1 x.2.1 x.2.2) y = SecSp.val x.2.2 y ∧ mapOf δ 𝔅 L hB (T.toG hβ M x).2.2 y = mapOf δ 𝔅 L hB (M.fwd (T.coS hβ x.1 x.2.1 x.2.2)) y := by
  have h1 : ∀ q, y ∉ 𝔅.disc (pairPt (B := B) q) := fun q => hy' _ (pairPt_mem q)
  have h2 : ∀ ξ : (SecSp 𝒜 h) 0, SecSp.tot D ξ y = SecSp.val ξ y := fun ξ => by rw [SecSp.tot, D.fld_off 𝒜 _ fun e => hy' _ (Or.inl e.pt_mem), zero_add]
  refine ⟨?_, mapOf_tau_off (hβ := hβ) h1⟩
  rw [← h2, ← h2]
  exact T.tot_md_off _ _ y hy h1

omit h₀ in
/-- **The levels at the anchors and the constraints of `F(x)`** are the linear conditions `conMap ξ = 0`. -/
theorem eventually_con_toG {A : Anchors B} {ℛ : RN N → RN N} (hA : AnchorsOffAll 𝔅 A) (K : Constraints 𝔅 A L.emb ℛ)
    (hc : ∀ᶠ p in 𝓝 (SecSp.cen 𝒜 h v₀), (anchorLevel 𝔅 L hB A (M.fwd p) = anchorLevel 𝔅 L hB A v₀ ∧ K.Sat L hB (M.fwd p)) ↔ conMap 𝒜 h K p = 0) :
    ∀ᶠ x in 𝓝 (srcCen v₀ 𝒜 h), (anchorLevel 𝔅 L hB A (T.toG hβ M x).2.2 = anchorLevel 𝔅 L hB A v₀ ∧ K.Sat L hB (T.toG hβ M x).2.2) ↔ conMap 𝒜 h K x.2.2 = 0 := by
  filter_upwards [(T.tendsto_coS hβ).eventually hc] with x hx
  have a1 : ∀ i, ∀ y ∈ A.Υ i, _ := fun i y hy => T.off_discs hβ M (A.off i y hy) (fun z hz => hA i y hy z hz) x
  have a2 : ∀ z ∈ K.pts, _ := fun z hz => T.off_discs hβ M (K.off_punct hz) (fun y hy => K.off_disc hz hy) x
  have e1 : anchorLevel 𝔅 L hB A (T.toG hβ M x).2.2 = anchorLevel 𝔅 L hB A (M.fwd (T.coS hβ x.1 x.2.1 x.2.2)) := by
    funext i
    rw [anchorLevel, anchorLevel]
    exact congrArg _ (Finset.sum_congr rfl fun y hy => congrArg Prod.fst (a1 i y hy).2)
  have e2 : K.Sat L hB (T.toG hβ M x).2.2 ↔ K.Sat L hB (M.fwd (T.coS hβ x.1 x.2.1 x.2.2)) :=
    forall₂_congr fun z hz => by rw [(a2 z hz).2, e1]
  have e3 : conMap 𝒜 h K (T.coS hβ x.1 x.2.1 x.2.2) = 0 ↔ conMap 𝒜 h K x.2.2 = 0 := by
    rw [conMap_eq_zero_iff, conMap_eq_zero_iff]
    refine and_congr (forall_congr' fun i => ?_) (forall₂_congr fun z hz => by rw [(a2 z hz).1])
    rw [meanL_apply, meanL_apply, Finset.sum_congr rfl fun y hy => congrArg Prod.fst (a1 i y hy).1]
  rw [e1, e2, hx, e3]

end SecSplice

end SFT.Filler
