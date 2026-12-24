import GWMemoir.General.TransversalConstraint
import GWMemoir.General.ExponentialNeighbourhoods

/-!
# The transversal constraint for the maps `ex_u(η)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, p. 56, and Definition 3.6
(7), (8): the transversal constraint construction "implanted into a manifold", for the sections
`η ∈ H^{3,δ₀}_c(S, u^*TQ)` along a smooth map `u : S → Q` on an arbitrary nodal surface.

* `HolAtlas.addDisc`: an atlas with one more disc; `HolAtlas.IsSeparated.addDisc`.
* `HolAtlas.readDisc`: the reading of a section in the disc `i`; `HolAtlas.readDisc_eq`;
  **`HolAtlas.contDiffOn_readDisc`**: `(η, z) ↦ η(z)` is of class `C^{m+1}` on
  `H^{3+m,δ_m}_c(S, u^*TQ) × {|z| < √2}`.
* `HolAtlas.readEx`: the map `ψ ∘ ex_u(η)` on the disc; `HolAtlas.contDiffOn_readEx`.
* **`HolAtlas.exists_transversalConstraint`**: if `ψ ∘ u` is an immersion at the centre of the disc
  and `H` is a complement of the image of its differential, then for small `η` the map `ex_u(η)`
  meets `ψ⁻¹(H)` in the disc at exactly one point `z_η`, transversally, and `η ↦ z_η`,
  `η ↦ ψ(ex_u(η)(z_η))` are sc-smooth.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

lemma IsTransversalDisc.congr {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : F → V} {H : Submodule ℝ V} {r : ℝ}
    (h : IsTransversalDisc f H r) {U : Set F} (hU : IsOpen U) (hr : closedBall 0 r ⊆ U)
    (hfg : ∀ z ∈ U, f z = g z) : IsTransversalDisc g H r := by
  have h1 : ∀ y ∈ closedBall (0 : F) r, fderiv ℝ g y = fderiv ℝ f y := fun y hy =>
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [hU.mem_nhds (hr hy)] with z hz using (hfg z hz).symm)
  exact ⟨fun x hx y hy hxy => h.injOn hx hy (by rw [hfg x (hr hx), hfg y (hr hy)]; exact hxy),
    fun y hy => by rw [h1 y hy]; exact h.immersion y hy,
    fun y hy => by rw [h1 y hy]; exact h.transversal y hy⟩

namespace HolAtlas

/-! ## 1. One more disc -/

/-- **An atlas with one more disc**, away from the nodal points. -/
def addDisc (A : HolAtlas (E := E) X u) (φ : OpenPartialHomeomorph X.S ℂ) (hφ : P1soHolChart X φ)
    (ht : closedBall 0 2 ⊆ φ.target) (hav : Disjoint φ.source (nodalPts X))
    (ψ : OpenPartialHomeomorph Q E) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (him : ∀ y ∈ φ.source, u y ∈ ψ.source) : HolAtlas (E := E) X u where
  ι := Option A.ι
  disc := fun o => o.elim φ A.disc
  disc_hol := fun o => by cases o <;> [exact hφ; exact A.disc_hol _]
  disc_target := fun o => by cases o <;> [exact ht; exact A.disc_target _]
  disc_avoid := fun o => by cases o <;> [exact hav; exact A.disc_avoid _]
  discQ := fun o => o.elim ψ A.discQ
  discQ_mem := fun o => by cases o <;> [exact hψ; exact A.discQ_mem _]
  disc_image := fun o => by cases o <;> [exact him; exact A.disc_image _]
  neck := A.neck
  neck_hol := A.neck_hol
  neck_mem := A.neck_mem
  neck_zero := A.neck_zero
  neck_target := A.neck_target
  neckQ := A.neckQ
  neckQ_mem := A.neckQ_mem
  neck_image := A.neck_image
  neckQ_pair := A.neckQ_pair
  cover := fun y => (A.cover y).imp (fun ⟨i, hi⟩ => ⟨some i, hi⟩) id

lemma IsSeparated.addDisc {A : HolAtlas (E := E) X u} (hA : A.IsSeparated)
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
    (ht : closedBall 0 2 ⊆ φ.target) (hav : Disjoint φ.source (nodalPts X))
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (him : ∀ y ∈ φ.source, u y ∈ ψ.source) :
    (A.addDisc φ hφ ht hav ψ hψ him).IsSeparated := hA

/-! ## 2. The reading of the sections in a disc -/

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The reading in the disc `i`, for `|z| < √2`, of the section represented by `v`. -/
def readDisc (i : A.ι) (v : (A.blocks δ h0 hmono) 0) (z : ℂ) : E :=
  (discCut (discStrip z))⁻¹ • vecE fun k => evH (discStrip z) (discBlock v i k)

lemma discStrip_mem_discD {z : ℂ} (hz : z ∈ ball (0 : ℂ) (√2)) : discStrip z ∈ discD := by
  have h := norm_stripDisc_sq (discStrip z)
  rw [stripDisc_discStrip] at h
  have h1 : ‖z‖ < √2 := mem_ball_zero_iff.1 hz
  have h2 : ‖z‖ ^ 2 < 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [norm_nonneg z, Real.sqrt_nonneg 2]
  simp only [discD, mem_ofPred_eq]
  linarith

lemma ball_sub_target (i : A.ι) : ball (0 : ℂ) (√2) ⊆ (A.disc i).target := fun z hz =>
  A.disc_target i (mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hz).le.trans (by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num)))

/-- `readDisc` is the reading of the represented section. -/
theorem readDisc_eq (hu : Continuous u) (i : A.ι) {η : Section E X} (hc : IsContSection u η)
    {v : (A.blocks δ h0 hmono) 0} (hr : IsRep η v) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (√2)) :
    readDisc i v z = rd (A.discQ i) (u ((A.disc i).symm z)) (η ((A.disc i).symm z)) := by
  have hp := discStrip_mem_discD hz
  have h1 : (fun k => evH (discStrip z) (discBlock v i k)) = discCut (discStrip z) •
      fun k => crd k (rd (A.discQ i) (u ((A.disc i).symm z)) (η ((A.disc i).symm z))) := by
    funext k
    rw [evH_eq_of_ae _ isOpen_discD discD_sub (continuousOn_discRep hu hc i k) (hr.1 i k) hp,
      discRep_apply, discPt, stripDisc_discStrip]
    rfl
  rw [readDisc, h1, map_smul, vecE_crd, smul_smul, inv_mul_cancel₀ (discCut_pos hp).ne', one_smul]

/-- The disc block of level `n`, as a bounded operator. -/
def discLvlL₀ (n : ℕ) (i : A.ι) (k : Fin (finrank ℝ E)) :
    (A.blocks δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) where
  toFun w := discLvl w i k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply (i, k)).comp continuous_fst

/-- The disc block of level `n`, in the space `H^{(n+1)+2,δ_n}`. -/
def discLvlL (n : ℕ) (i : A.ι) (k : Fin (finrank ℝ E)) :
    (A.blocks δ h0 hmono) n →L[ℝ] H (n + 1 + 2) (Neck.δ_nonneg δ h0 hmono n) :=
  (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
    (show n + 1 + 2 ≤ 3 + n by omega) le_rfl).comp (discLvlL₀ n i k)

lemma val_discLvlL (n : ℕ) (i : A.ι) (k : Fin (finrank ℝ E)) (w : (A.blocks δ h0 hmono) n) :
    H.val (discLvlL n i k w) = H.val (discLvl w i k) :=
  valCLM_inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
    (show n + 1 + 2 ≤ 3 + n by omega) le_rfl _

/-- **The evaluation `(η, z) ↦ η(z)` is of class `C^{n+1}` on level `n`**, read in a disc of the
atlas. -/
theorem contDiffOn_readDisc (i : A.ι) (n : ℕ) : ContDiffOn ℝ (n + 1)
    (fun x : (A.blocks δ h0 hmono) n × ℂ => readDisc i ((A.blocks δ h0 hmono).toBase n x.1) x.2)
    (univ ×ˢ ball (0 : ℂ) (√2)) := by
  have h1 : ∀ k, ContDiff ℝ (n + 1) fun x : (A.blocks δ h0 hmono) n × ℂ =>
      evH (discStrip x.2) (discBlock ((A.blocks δ h0 hmono).toBase n x.1) i k) := fun k => by
    have h2 := (contDiff_evS (hd := Neck.δ_nonneg δ h0 hmono n) (n + 1)).comp
      (((discLvlL (A := A) (h0 := h0) (hmono := hmono) n i k).contDiff.comp contDiff_fst).prodMk
        ((contDiff_discStrip.of_le (by exact_mod_cast le_top)).comp
          (contDiff_snd (E := (A.blocks δ h0 hmono) n))))
    rw [Nat.cast_add, Nat.cast_one] at h2
    have h4 : (fun x : (A.blocks δ h0 hmono) n × ℂ =>
        evH (discStrip x.2) (discBlock ((A.blocks δ h0 hmono).toBase n x.1) i k)) =
        fun x => evS (n + 1) (discStrip x.2) (discLvlL n i k x.1) := funext fun x =>
      (evS_eq_evH (discStrip x.2) (discLvlL n i k x.1)
        (discBlock ((A.blocks δ h0 hmono).toBase n x.1) i k)
        ((val_discLvlL n i k x.1).trans (val_discBlock_toBase x.1 i k).symm)).symm
    rw [h4]
    exact h2
  have h3 : ContDiffOn ℝ (n + 1) (fun x : (A.blocks δ h0 hmono) n × ℂ =>
      (discCut (discStrip x.2))⁻¹) (univ ×ˢ ball (0 : ℂ) (√2)) := by
    refine ContDiffOn.inv (((contDiff_discCut.comp contDiff_discStrip).of_le
      (by exact_mod_cast le_top)).comp contDiff_snd).contDiffOn fun x hx => ?_
    exact (discCut_pos (discStrip_mem_discD hx.2)).ne'
  exact h3.smul (vecE.contDiff.comp (contDiff_pi.2 h1)).contDiffOn

/-! ## 3. The maps `ex_u(η)` in charts -/

variable (L : LocalAddition E Q) (ψ : OpenPartialHomeomorph Q E)

/-- The vector with the coordinate `w` in the disc `i`, at the point with the coordinate `z`. -/
def discVec (A : HolAtlas (E := E) X u) (i : A.ι) (x : ℂ × E) : TangentBundle 𝓘(ℝ, E) Q :=
  ⟨u ((A.disc i).symm x.1), rdInv (A.discQ i) (u ((A.disc i).symm x.1)) x.2⟩

/-- The pairs `(z, w)` for which `ψ(ex(w))` is defined. -/
def exDom (A : HolAtlas (E := E) X u) (i : A.ι) : Set (ℂ × E) :=
  {x | x.1 ∈ ball (0 : ℂ) (√2) ∧ A.discVec i x ∈ L.O ∧ L.ex (A.discVec i x) ∈ ψ.source}

theorem contMDiffOn_discVec (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (i : A.ι) :
    ContMDiffOn 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E).tangent ∞ (A.discVec i) (ball (0 : ℂ) (√2) ×ˢ univ) := by
  have ha : ContDiffOn ℝ ∞ (fun z => A.discQ i (u ((A.disc i).symm z))) (ball (0 : ℂ) (√2)) :=
    fun z hz => by
      have ht := ball_sub_target i hz
      have hs := A.disc_image i _ ((A.disc i).map_target ht)
      exact (((isSmoothChart_of_mem_maximalAtlas (A.discQ_mem i)).contMDiffAt hs).comp z
        (hu.contMDiffAt.comp z ((A.disc_hol i).smooth_symm z ht))).contDiffAt.contDiffWithinAt
  have hb : ContDiffOn ℝ ∞ (fun x : ℂ × E => (A.discQ i (u ((A.disc i).symm x.1)), x.2))
      (ball (0 : ℂ) (√2) ×ˢ univ) :=
    (ha.comp contDiffOn_fst fun x hx => hx.1).prodMk contDiffOn_snd
  refine ((contMDiffOn_tangentSymm (A.discQ_mem i)).comp hb.contMDiffOn fun x hx => ?_).congr
    fun x hx => ?_
  · exact ⟨(A.discQ i).map_source (A.disc_image i _ ((A.disc i).map_target
      (ball_sub_target i hx.1))), mem_univ _⟩
  · have hs := A.disc_image i _ ((A.disc i).map_target (ball_sub_target i hx.1))
    have h1 := (A.discQ i).left_inv hs
    refine Bundle.TotalSpace.ext h1.symm ?_
    exact HEq.rfl

theorem isOpen_exDom (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (i : A.ι) :
    IsOpen (A.exDom L ψ i) := by
  have h1 := (contMDiffOn_discVec (A := A) hu i).continuousOn
  have h2 := h1.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ)
    (L.smooth.continuousOn.isOpen_inter_preimage L.isOpen ψ.open_source)
  convert h2 using 1
  ext x
  simp only [exDom, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage]

/-- `ψ ∘ ex` in the coordinates of the disc `i`. -/
def exMap (A : HolAtlas (E := E) X u) (i : A.ι) (x : ℂ × E) : E := ψ (L.ex (A.discVec i x))

theorem contDiffOn_exMap (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (i : A.ι) :
    ContDiffOn ℝ ∞ (A.exMap L ψ i) (A.exDom L ψ i) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) ∞ (fun x => L.ex (A.discVec i x)) (A.exDom L ψ i) :=
    L.smooth.comp ((contMDiffOn_discVec hu i).mono fun x hx => ⟨hx.1, mem_univ _⟩)
      fun x hx => hx.2.1
  exact ((contMDiffOn_of_mem_maximalAtlas hψ).comp h1 fun x hx => hx.2.2).contDiffOn

/-- The map `ψ ∘ ex_u(η)` on the disc `i`, as a function of the representative of `η`. -/
def readEx (i : A.ι) (x : (A.blocks δ h0 hmono) 0 × ℂ) : E :=
  A.exMap L ψ i (x.2, readDisc i x.1 x.2)

/-- It is `ψ ∘ ex_u(η)`. -/
theorem readEx_eq (hu : Continuous u) (i : A.ι) {η : Section E X} (hc : IsContSection u η)
    {v : (A.blocks δ h0 hmono) 0} (hr : IsRep η v) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (√2)) :
    A.discVec i (z, readDisc i v z) = ⟨u ((A.disc i).symm z), η ((A.disc i).symm z)⟩ ∧
      readEx L ψ i (v, z) = ψ (L.ex ⟨u ((A.disc i).symm z), η ((A.disc i).symm z)⟩) := by
  have h1 : A.discVec i (z, readDisc i v z) =
      ⟨u ((A.disc i).symm z), η ((A.disc i).symm z)⟩ := by
    have hs := A.disc_image i _ ((A.disc i).map_target (ball_sub_target i hz))
    simp only [discVec, readDisc_eq hu i hc hr hz, rdInv_rd (A.discQ_mem i) hs]
  exact ⟨h1, by rw [readEx, exMap, h1]⟩

/-- The representatives whose values on the disc of radius `r` lie in the domain of `ψ ∘ ex`. -/
def exOpen (i : A.ι) (r : ℝ) : Set ((A.blocks δ h0 hmono) 0) :=
  {v | ∀ z ∈ closedBall (0 : ℂ) r, (z, readDisc i v z) ∈ A.exDom L ψ i}

lemma continuousOn_readDisc (i : A.ι) : ContinuousOn
    (fun x : (A.blocks δ h0 hmono) 0 × ℂ => readDisc i x.1 x.2) (univ ×ˢ ball (0 : ℂ) (√2)) :=
  (contDiffOn_readDisc i 0).continuousOn

theorem isOpen_exOpen (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (i : A.ι) {r : ℝ} (hr : r < √2) :
    IsOpen (exOpen (h0 := h0) (hmono := hmono) L ψ i r) := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  refine (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually
    (x₀ := v) (P := fun v z => (z, readDisc i v z) ∈ A.exDom L ψ i) fun z hz => ?_
  have hz' : (v, z) ∈ (univ : Set ((A.blocks δ h0 hmono) 0)) ×ˢ ball (0 : ℂ) (√2) :=
    ⟨mem_univ _, closedBall_subset_ball hr hz⟩
  have h1 : ContinuousAt (fun x : (A.blocks δ h0 hmono) 0 × ℂ => (x.2, readDisc i x.1 x.2))
      (v, z) := continuousAt_snd.prodMk ((continuousOn_readDisc i).continuousAt
        ((isOpen_univ.prod isOpen_ball).mem_nhds hz'))
  exact h1.preimage_mem_nhds ((isOpen_exDom L ψ hu i).mem_nhds (hv z hz))

/-- **`(η, z) ↦ ψ(ex_u(η)(z))` is of class `C^{n+1}` on level `n`.** -/
theorem contDiffOn_readEx (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (i : A.ι) {r : ℝ} (hr : r < √2) (n : ℕ) :
    ContDiffOn ℝ (n + 1) (fun x : (A.blocks δ h0 hmono) n × ℂ =>
      readEx L ψ i ((A.blocks δ h0 hmono).toBase n x.1, x.2))
      (((A.blocks δ h0 hmono).toBase n ⁻¹' exOpen L ψ i r) ×ˢ ball (0 : ℂ) r) := by
  have h1 : ContDiffOn ℝ (n + 1) (fun x : (A.blocks δ h0 hmono) n × ℂ =>
      (x.2, readDisc i ((A.blocks δ h0 hmono).toBase n x.1) x.2))
      (((A.blocks δ h0 hmono).toBase n ⁻¹' exOpen L ψ i r) ×ˢ ball (0 : ℂ) r) :=
    contDiffOn_snd.prodMk ((contDiffOn_readDisc i n).mono
      (prod_mono (subset_univ _) (ball_subset_ball hr.le)))
  exact ((contDiffOn_exMap L ψ hu hψ i).of_le (by exact_mod_cast le_top)).comp h1 fun x hx =>
    hx.1 x.2 (ball_subset_closedBall hx.2)

/-! ## 4. The transversal constraint -/

/-- The representatives of the elements of level `n`. -/
def coeLvl (hd : A.SectionsDense δ h0 hmono) (n : ℕ) :
    (A.sectionSc δ h0 hmono hd) n →L[ℝ] (A.blocks δ h0 hmono) n :=
  ((A.blocks δ h0 hmono).levelSub (A.sectionSpace δ h0 hmono) n).subtypeL

/-- **The transversal constraint construction for the maps `ex_u(η)`** (memoir p. 56).  Let `u` be
smooth, let `ψ` be a chart of `Q` with `ψ(u(z₀)) = 0` at the centre `z₀` of the disc `i`, let
`ψ ∘ u` have an injective differential at `z₀` and let `H` be a complement of its image.  For small
`r` and `0 < r' < r` there is an open neighbourhood `O` of `0` in `H^{3,δ₀}_c(S, u^*TQ)` and
`β : O → {|z| < r'}` such that for `η ∈ O` the map `ψ ∘ ex_u(η)` is defined on the disc of radius
`r`, is there an injective immersion transversal to `H`, and meets `H` exactly at `β(η)`; the maps
`η ↦ β(η)` and `η ↦ ψ(ex_u(η)(β(η)))` are sc-smooth. -/
theorem exists_transversalConstraint (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (i : A.ι)
    (hs : u ((A.disc i).symm 0) ∈ ψ.source) (hz : ψ (u ((A.disc i).symm 0)) = 0)
    (hinj : Injective (fderiv ℝ (fun z => ψ (u ((A.disc i).symm z))) 0)) {H : Submodule ℝ E}
    (hH : IsCompl (LinearMap.range
      (fderiv ℝ (fun z => ψ (u ((A.disc i).symm z))) 0 : ℂ →ₗ[ℝ] E)) H)
    (hd : A.SectionsDense δ h0 hmono) :
    ∃ r₀ > 0, r₀ < √2 ∧ ∀ r, 0 < r → r ≤ r₀ → ∀ r', 0 < r' → r' < r →
      ∃ (O : Set ((A.sectionSc δ h0 hmono hd) 0)) (β : (A.sectionSc δ h0 hmono hd) 0 → ℂ)
        (q : (A.sectionSc δ h0 hmono hd) 0 → E), IsOpen O ∧ 0 ∈ O ∧
        (∀ (η : Section E X) (v : (A.sectionSc δ h0 hmono hd) 0), v ∈ O → IsContSection u η →
          IsRep η v.1 →
          (∀ z ∈ closedBall (0 : ℂ) r,
            (⟨u ((A.disc i).symm z), η ((A.disc i).symm z)⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O ∧
            L.ex ⟨u ((A.disc i).symm z), η ((A.disc i).symm z)⟩ ∈ ψ.source) ∧
          IsTransversalDisc (fun z => ψ (L.ex ⟨u ((A.disc i).symm z), η ((A.disc i).symm z)⟩))
            H r ∧
          β v ∈ ball 0 r' ∧
          q v = ψ (L.ex ⟨u ((A.disc i).symm (β v)), η ((A.disc i).symm (β v))⟩) ∧ q v ∈ H ∧
          ∀ z ∈ closedBall (0 : ℂ) r,
            ψ (L.ex ⟨u ((A.disc i).symm z), η ((A.disc i).symm z)⟩) ∈ H → z = β v) ∧
        IsScSmooth (E := A.sectionSc δ h0 hmono hd) (F := ScBanach.const ℂ) O β ∧
        IsScSmooth (E := A.sectionSc δ h0 hmono hd) (F := ScBanach.const E) O q := by
  set z₀ := (A.disc i).symm 0
  have h0t : (0 : ℂ) ∈ ball (0 : ℂ) (√2) := mem_ball_self (by positivity)
  let f : ℂ → E := fun z => ψ (u ((A.disc i).symm z))
  have hcu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z => u ((A.disc i).symm z)) 0 :=
    hu.contMDiffAt.comp 0 ((A.disc_hol i).smooth_symm 0 (ball_sub_target i h0t))
  have hf : ContDiffAt ℝ 1 f 0 :=
    ((((isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt hs).comp (0 : ℂ) hcu).contDiffAt).of_le
      (by exact_mod_cast le_top)
  -- the radius on which `ψ ∘ u` is defined
  obtain ⟨R, hR, hR2, hRs⟩ : ∃ R > 0, R < √2 ∧ ∀ z ∈ closedBall (0 : ℂ) R,
      u ((A.disc i).symm z) ∈ ψ.source := by
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1
      (hcu.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hs))
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, (min_le_right _ _).trans_lt
      (Real.lt_sqrt_of_sq_lt (by norm_num)), fun z hz => h1 ?_⟩
    exact closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε)) hz
  let W : Set ((A.sectionSc δ h0 hmono hd) 0) := {v | v.1 ∈ exOpen L ψ i R}
  have hW : IsOpen W := (isOpen_exOpen L ψ hu i hR2).preimage continuous_subtype_val
  let Φ : (A.sectionSc δ h0 hmono hd) 0 × ℂ → E := fun x => readEx L ψ i (x.1.1, x.2)
  have hΦ : ∀ n : ℕ, ContDiffOn ℝ (n + 1) (fun x : (A.sectionSc δ h0 hmono hd) n × ℂ =>
      Φ ((A.sectionSc δ h0 hmono hd).toBase n x.1, x.2))
      (((A.sectionSc δ h0 hmono hd).toBase n ⁻¹' W) ×ˢ ball 0 R) := fun n => by
    have hb : ∀ x : (A.sectionSc δ h0 hmono hd) n, ((A.sectionSc δ h0 hmono hd).toBase n x).1 =
        (A.blocks δ h0 hmono).toBase n x.1 := fun x =>
      (A.blocks δ h0 hmono).ofSubspaceScale_coe_toBase hd.1 n x
    have h1 : ContDiff ℝ (n + 1) (fun x : (A.sectionSc δ h0 hmono hd) n × ℂ =>
        (coeLvl hd n x.1, x.2)) :=
      ((coeLvl hd n).contDiff.comp contDiff_fst).prodMk contDiff_snd
    refine ((contDiffOn_readEx (h0 := h0) (hmono := hmono) L ψ hu hψ i hR2 n).comp h1.contDiffOn
      fun x hx => ⟨?_, hx.2⟩).congr fun x _ => ?_
    · have h2 : ((A.sectionSc δ h0 hmono hd).toBase n x.1).1 ∈ exOpen L ψ i R := hx.1
      rw [hb] at h2
      exact h2
    · simp only [Φ, hb, comp_apply]; rfl
  obtain ⟨r₀, hr₀, hr₀R, hkey⟩ := memoir_proposition_2_54 hW hR hΦ hf hz hinj hH
  refine ⟨r₀, hr₀, hr₀R.trans hR2, fun r hr hrr r' hr' hrr' => ?_⟩
  obtain ⟨ε, hε, hO, β, hβ, h1, h2⟩ := hkey r hr hrr r' hr' hrr'
  have hrR : closedBall (0 : ℂ) r ⊆ closedBall 0 R :=
    closedBall_subset_closedBall (hrr.trans hr₀R.le)
  have hr2 : closedBall (0 : ℂ) r ⊆ ball 0 (√2) := closedBall_subset_ball
    ((hrr.trans hr₀R.le).trans_lt hR2)
  refine ⟨_, β, fun v => Φ (v, β v), hO, ?_, fun η v hv hc hrep => ?_, h1, h2⟩
  · -- the zero section
    have h3 : ∀ z ∈ ball (0 : ℂ) (√2),
        A.discVec i (z, readDisc i (0 : (A.blocks δ h0 hmono) 0) z) =
          ⟨u ((A.disc i).symm z), 0⟩ ∧ readEx L ψ i ((0 : (A.blocks δ h0 hmono) 0), z) = f z := by
      intro z hz'
      have h4 := readEx_eq L ψ hu.continuous i (isContSection_zero (u := u))
        (isRep_zero (A := A) (h0 := h0) (hmono := hmono)) hz'
      refine ⟨h4.1, h4.2.trans ?_⟩
      exact congrArg ψ (L.ex_zero _)
    refine ⟨fun z hz' => ?_, fun y hy => ?_⟩
    · have h4 := (h3 z (closedBall_subset_ball hR2 hz')).1
      refine ⟨closedBall_subset_ball hR2 hz', ?_, ?_⟩
      · exact h4 ▸ L.zero_mem _
      · change L.ex (A.discVec i (z, readDisc i (0 : (A.blocks δ h0 hmono) 0) z)) ∈ _
        rw [h4, L.ex_zero]
        exact hRs z hz'
    · have h4 : (fun z => Φ (0, z)) =ᶠ[𝓝 y] f := by
        filter_upwards [isOpen_ball.mem_nhds (hr2 hy)] with z hz' using (h3 z hz').2
      have h5 : Φ (0, y) = f y := h4.self_of_nhds
      rw [h4.fderiv_eq, h5, sub_self, sub_self, norm_zero, norm_zero]
      exact ⟨hε, hε⟩
  · obtain ⟨h3, h4, h5, h6⟩ := hβ v hv
    have h7 := fun z hz' => readEx_eq L ψ hu.continuous i hc hrep (z := z) hz'
    refine ⟨fun z hz' => ?_, h3.congr isOpen_ball hr2 fun z hz' => (h7 z hz').2, h4,
      (h7 _ (hr2 (ball_subset_closedBall (ball_subset_ball hrr'.le h4)))).2, h5,
      fun z hz' h => h6 z hz' ?_⟩
    · have h8 := hv.1 z (hrR hz')
      rw [← (h7 z (hr2 hz')).1]
      exact h8.2
    · change readEx L ψ i (v.1, z) ∈ H
      rw [(h7 z (hr2 hz')).2]
      exact h

end HolAtlas

end GWMemoir.General
