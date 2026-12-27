import SFT.Perturbation.ProductPositionCharts
import SFT.Building.PartGlueMap
import SFT.Building.NaturalPull
import Polyfold.Chapter2.ScOperatorProdMap
import Polyfold.Chapter2.TangentLift

/-!
# The extension of the parameters from a part of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 8.4, §18.3.

Let `C` be a part of `B` with one floor, by the embedding `e` of the surfaces. The restriction of the parameters `(r, a, ũ, v)` to `C` is the map `BuildingData.Agree.resG` together with the restriction of the deformation parameters. Here are linear maps in
the other direction: a variation of the parameters of `C` is a variation of those of `B` which is `0` on the other parts.

* `EndSystem.EmbCompat.exists_extOp`: extension of functions by `0` from an open and closed part.
* `BuildingData.IsRestr.extPar`: the asymptotic constants and the phases; `cst_extPar`, `phase_extPar`.
* `BuildingData.IsRestr.extZ`: the maps; `resZ_add_extZ`: the restriction of `v + ext(w)` to `C` is the one of `v` plus `w`, the restrictions to parts which are disjoint from `C` do not change, and the map does not change off `C`.
* `BuildingData.Agree.extA`: the gluing parameters at the nodal pairs.
* `exists_defPar_ext`: the deformation parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. Functions -/

namespace EndSystem.EmbCompat

variable {X Y : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {ι : Y.S → X.S} {W' : EndSystem Y} {W : EndSystem X}

open Classical in
/-- Extension by `0`. -/
def ext0 {G : Type} [Zero G] (ι : Y.S → X.S) (f : Y.S → G) (x : X.S) : G := if h : ∃ y, ι y = x then f h.choose else 0

theorem ext0_apply {G : Type} [Zero G] (hι : Injective ι) (f : Y.S → G) (y : Y.S) : ext0 (X := X) ι f (ι y) = f y := by
  have h : ∃ z, ι z = ι y := ⟨y, rfl⟩
  rw [ext0, dif_pos h, hι h.choose_spec]

theorem ext0_off {G : Type} [Zero G] (f : Y.S → G) {x : X.S} (h : x ∉ range ι) : ext0 (X := X) ι f x = 0 := dif_neg h

/-- **The extension by `0` of a function of the class**, if the points and the pairs in the image correspond. -/
theorem ext0_mem (h : EmbCompat ι W' W) (hΓ : ∀ y, ι y ∈ W.Γ → y ∈ W'.Γ) (hD : ∀ x y, s(x, y) ∈ W.D → x ∈ range ι → y ∈ range ι) (hD' : ∀ x y, s(ι x, ι y) ∈ W.D → s(x, y) ∈ W'.D)
    {f : Y.S → F} (hf : f ∈ W'.maps F ℓ hℓ m) : ext0 (X := X) ι f ∈ W.maps F ℓ hℓ m := by
  have hj := h.emb.emb.injective
  have hoff : ∀ x ∉ range ι, ∀ᶠ z in 𝓝 x, (0 : F) = ext0 (X := X) ι f z := fun x hx => by
    filter_upwards [h.emb.isClopen_range.compl.isOpen.mem_nhds hx] with z hz
    exact (ext0_off f hz).symm
  have hcomp : (fun y => ext0 (X := X) ι f (ι y)) = f := funext fun y => ext0_apply hj f y
  have hc : Continuous (ext0 (X := X) ι f) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hx
      refine h.emb.emb.continuousAt_iff.1 ?_
      change ContinuousAt (fun y => ext0 (X := X) ι f (ι y)) y
      rw [hcomp]; exact hf.1.continuousAt
    · exact continuousAt_const.congr (hoff x hx)
  have hf0 := hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have hc' : ∀ x, ∀ᶠ y in 𝓝 x, ContinuousAt (ext0 (X := X) ι f) y := fun x => Eventually.of_forall fun y => hc.continuousAt
  refine ⟨hc, fun x hx => ?_, fun x y hxy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h6 : x ∈ range ι
    · obtain ⟨y, rfl⟩ := h6
      rw [ext0_apply hj, h2 y (hΓ y hx)]
    · exact ext0_off f h6
  · by_cases h6 : x ∈ range ι
    · obtain ⟨z', rfl⟩ := hD x y hxy h6
      obtain ⟨z, rfl⟩ := h6
      rw [ext0_apply hj, ext0_apply hj, h3 z z' (hD' z z' hxy)]
    · rw [ext0_off f h6, ext0_off f fun h7 => h6 (hD y x (Sym2.eq_swap ▸ hxy) h7)]
  · by_cases h6 : x ∈ range ι
    · obtain ⟨y, rfl⟩ := h6
      have h7 := h.pts y hx
      rw [← h.w m y h7]
      refine h.emb.isClassNear_iff.1 ?_
      rw [hcomp]; exact h4 y h7
    · refine (NodedSurface.isClassNear_iff_exists (W.w_nonneg m x) (hc' x)).2 ?_
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hoff x h6)
      exact ⟨φ, hφ, (EndClass.const (W.w_nonneg m x) (ext0 (X := X) ι f x)).congr (s₁ := s) fun p hp => (ext0_off f h6).trans (hs p hp).2⟩
  · by_cases h6 : x ∈ range ι
    · obtain ⟨y, rfl⟩ := h6
      refine (h.emb.isHlocNear_iff (hc' _)).1 ?_
      rw [hcomp]; exact h5 y fun h7 => hx (h.mem_pts h7)
    · exact (NodedSurface.isHlocNear_iff (hc' x)).2 (NodedSurface.hloc_congr (NodedSurface.hloc_const 0) (hoff x h6))

/-- **Extension by `0` is an sc-operator.** -/
theorem exists_extOp (h : EmbCompat ι W' W) (hΓ : ∀ y, ι y ∈ W.Γ → y ∈ W'.Γ) (hD : ∀ x y, s(x, y) ∈ W.D → x ∈ range ι → y ∈ range ι) (hD' : ∀ x y, s(ι x, ι y) ∈ W.D → s(x, y) ∈ W'.D) (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (W'.sp F ℓ hℓ) (W.sp F ℓ hℓ), (∀ m v y, W.ev F hℓ m (ι y) (T m v) = W'.ev F hℓ m y v) ∧ ∀ m v, ∀ x ∉ range ι, W.ev F hℓ m x (T m v) = 0 := by
  have key : ∀ (v : (W'.sp F ℓ hℓ) 0) x, ext0 (X := X) ι (fun y => W'.ev F hℓ 0 y) x v = ext0 (X := X) ι (fun y => W'.ev F hℓ 0 y v) x := fun v x => by
    by_cases hx : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hx
      rw [ext0_apply h.emb.emb.injective, ext0_apply h.emb.emb.injective]
    · rw [ext0_off _ hx, ext0_off _ hx]; rfl
  obtain ⟨T, hT⟩ := exists_opTo (E := W'.sp F ℓ hℓ) (W := W) (hℓ := hℓ) (ext0 (X := X) ι fun y => W'.ev F hℓ 0 y) fun m v => by
    simp only [key, ev_toBase]
    exact h.ext0_mem hΓ hD hD' (ev_mem v)
  refine ⟨T, fun m v y => ?_, fun m v x hx => ?_⟩
  · rw [hT, key, ext0_apply h.emb.emb.injective, ev_toBase]
  · rw [hT, key, ext0_off _ hx]

end EndSystem.EmbCompat

/-! ## 2. The asymptotic constants and the phases -/

section Data

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {I I' I₁ : Type} [Finite I] [Finite I'] [Finite I₁] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {C₁ : BuildingData H (NodedSurface.sigma Y₁)}
  {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S}

namespace PEnd

theorem cst_add' (a : PEnd B) (m m' : NPar B) : a.cst (m + m') = a.cst m + a.cst m' := by rcases a with z | z | z <;> rfl
theorem phase_add' (a : PEnd B) (m m' : NPar B) : a.phase (m + m') = a.phase m + a.phase m' := by
  rcases a with z | z | z
  · rfl
  · simp only [phase, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · rfl
theorem cst_smul (a : PEnd B) (t : ℝ) (m : NPar B) : a.cst (t • m) = t * a.cst m := by rcases a with z | z | z <;> rfl
theorem phase_smul (a : PEnd B) (t : ℝ) (m : NPar B) : a.phase (t • m) = t * a.phase m := by
  rcases a with z | z | z
  · rfl
  · simp only [phase, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
  · rfl

/-- The constants and the phases at all ends determine the parameters. -/
theorem ext_par {m m' : NPar B} (h : ∀ a : PEnd B, a.cst m = a.cst m' ∧ a.phase m = a.phase m') : m = m' := by
  refine Prod.ext (funext fun z => ?_) (funext fun z => Prod.ext (h (.inr (.inr z))).1 (h (.inr (.inr z))).2)
  have h1 := h (.inl z)
  have h2 := h (.inr (.inl z))
  refine Prod.ext h1.1 (Prod.ext h2.1 (Prod.ext h1.2 ?_))
  have h3 := h2.2
  have h4 : (m.1 z).2.2.1 = (m'.1 z).2.2.1 := h1.2
  simp only [phase] at h3
  rw [h4] at h3
  exact mul_left_cancel₀ (covOf_ne_zero _) (add_left_cancel h3)

open Classical in
/-- The constant and the phase at the end of `C` which is mapped to `x`; `0` if there is none. -/
def valAt (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (m : NPar C) (x : (NodedSurface.sigma Y).S) : ℝ × ℝ :=
  if h : ∃ a : PEnd C, e a.pt = x then (h.choose.cst m, h.choose.phase m) else 0

theorem valAt_pt {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (hC : C.IsBuilding k δ₁) (he : Injective e) (m : NPar C) (a : PEnd C) : valAt e m (e a.pt) = (a.cst m, a.phase m) := by
  have h : ∃ a' : PEnd C, e a'.pt = e a.pt := ⟨a, rfl⟩
  rw [valAt, dif_pos h, PEnd.pt_injective hC (he h.choose_spec)]

theorem valAt_off (m : NPar C) {x : (NodedSurface.sigma Y).S} (h : x ∉ range e) : valAt e m x = 0 := dif_neg fun ⟨_, ha⟩ => h ⟨_, ha⟩

theorem valAt_add (m m' : NPar C) (x : (NodedSurface.sigma Y).S) : valAt e (m + m') x = valAt e m x + valAt e m' x := by
  by_cases h : ∃ a : PEnd C, e a.pt = x
  · rw [valAt, valAt, valAt, dif_pos h, dif_pos h, dif_pos h, cst_add', phase_add']; rfl
  · rw [valAt, valAt, valAt, dif_neg h, dif_neg h, dif_neg h, add_zero]

theorem valAt_smul (t : ℝ) (m : NPar C) (x : (NodedSurface.sigma Y).S) : valAt e (t • m) x = t • valAt e m x := by
  by_cases h : ∃ a : PEnd C, e a.pt = x
  · rw [valAt, valAt, dif_pos h, dif_pos h, cst_smul, phase_smul]; rfl
  · rw [valAt, valAt, dif_neg h, dif_neg h, smul_zero]

end PEnd

namespace BuildingData.IsRestr

variable (B) in
/-- **The parameters of `B` with the constants and the phases of `m` at the ends in `C`** and `0` at the other ends. -/
def extPar (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) : NPar C →ₗ[ℝ] NPar B where
  toFun m := (fun z => ((PEnd.valAt e m z.1.1).1, (PEnd.valAt e m z.1.2).1, (PEnd.valAt e m z.1.1).2, ((PEnd.valAt e m z.1.2).2 - (PEnd.valAt e m z.1.1).2) / covOf B z.1.1),
    fun z => ((PEnd.valAt e m z.1).1, (PEnd.valAt e m z.1).2))
  map_add' m m' := by
    simp only [PEnd.valAt_add]
    refine Prod.ext (funext fun z => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]; ring
  map_smul' t m := by
    simp only [PEnd.valAt_smul]
    refine Prod.ext (funext fun z => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem cst_extPar (m : NPar C) (a : PEnd B) : a.cst (extPar B e m) = (PEnd.valAt e m a.pt).1 := by rcases a with z | z | z <;> rfl

theorem phase_extPar (m : NPar C) (a : PEnd B) : a.phase (extPar B e m) = (PEnd.valAt e m a.pt).2 := by
  rcases a with z | z | z
  · rfl
  · change (PEnd.valAt e m z.1.1).2 + covOf B z.1.1 * (((PEnd.valAt e m z.1.2).2 - (PEnd.valAt e m z.1.1).2) / covOf B z.1.1) = (PEnd.valAt e m z.1.2).2
    rw [mul_div_cancel₀ _ (covOf_ne_zero _)]; ring
  · rfl

variable (hR : C.IsRestr B e)

/-- A building with one floor has no interface pairs. -/
theorem _root_.SFT.isEmpty_ifacePair {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (hC : C.IsBuilding k δ₁) (hT : C.top = 0) : IsEmpty (IfacePair C) := ⟨fun z => by
  have h1 := z.2.2
  have h2 := hC.floor_le z.1.2
  omega⟩

theorem resPar_add_extPar {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (hC : C.IsBuilding k δ₁) (hT : C.top = 0) (κ : IfacePair C → ℤ) (m : NPar B) (m' : NPar C) : hR.resPar κ (m + extPar B e m') = hR.resPar κ m + m' := by
  have := isEmpty_ifacePair hC hT
  refine Prod.ext (funext fun z => isEmptyElim z) (funext fun z => ?_)
  have h1 := cst_extPar (e := e) m' (hR.pEnd (.inr (.inr z)))
  have h2 := phase_extPar (e := e) m' (hR.pEnd (.inr (.inr z)))
  rw [hR.pt_pEnd, PEnd.valAt_pt hC hR.emb.injective] at h1 h2
  exact Prod.ext ((PEnd.cst_add' _ _ _).trans (congrArg _ h1)) ((PEnd.phase_add' _ _ _).trans (congrArg _ h2))

theorem resPar_add_extPar_of_disjoint {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (hR₁ : C₁.IsRestr B e₁) (hC₁ : C₁.IsBuilding k δ₁) (hT : C₁.top = 0) (hd : Disjoint (range e₁) (range e)) (κ : IfacePair C₁ → ℤ) (m : NPar B) (m' : NPar C) :
    hR₁.resPar κ (m + extPar B e m') = hR₁.resPar κ m := by
  have := isEmpty_ifacePair hC₁ hT
  refine Prod.ext (funext fun z => isEmptyElim z) (funext fun z => ?_)
  have h1 := cst_extPar (e := e) m' (hR₁.pEnd (.inr (.inr z)))
  have h2 := phase_extPar (e := e) m' (hR₁.pEnd (.inr (.inr z)))
  rw [hR₁.pt_pEnd, PEnd.valAt_off _ (disjoint_left.1 hd ⟨_, rfl⟩)] at h1 h2
  exact Prod.ext ((PEnd.cst_add' _ _ _).trans ((congrArg _ h1).trans (add_zero _))) ((PEnd.phase_add' _ _ _).trans ((congrArg _ h2).trans (add_zero _)))

end BuildingData.IsRestr

/-! ## 3. The maps -/

namespace BuildingData.Agree

variable {l : ℕ} {δ : WeightSequence J} (hA : BuildingData.Agree e C B l) (hC : C.IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hR : C.IsRestr B e) (N : ℕ)
include hA

include hR in
theorem exists_extE : ∃ T : ScOperator ((endSystem δ hC).sp (ℝ × RN N) 3 (by norm_num)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)),
    (∀ m v y, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) m (e y) (T m v) = (endSystem δ hC).ev (ℝ × RN N) (by norm_num) m y v) ∧ ∀ m v, ∀ x ∉ range e, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) m x (T m v) = 0 :=
  (hR.embCompat hC hB).exists_extOp (fun y => (hR.punct y).1)
    (by
      rintro x y hxy ⟨x, rfl⟩
      exact hA.node_mem x y ⟨hxy.1, (notMem_punct_of_node hB hxy.1 (hxy.2 _ (Sym2.mem_mk_left _ _))).2⟩)
    (fun x y hxy => ⟨(hA.nodes x y).1 hxy.1, fun z hz => by
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact fun h => hxy.2 _ (Sym2.mem_mk_left _ _) ((hR.punct _).2 h)
      · exact fun h => hxy.2 _ (Sym2.mem_mk_right _ _) ((hR.punct _).2 h)⟩) (by norm_num)

/-- **The extension of the parameters of the maps** by `0`. -/
def extZ : ScOperator (ZSp δ hC N) (ZSp δ hB N) :=
  letI := hB.fintypeFree
  letI := hC.fintypeFree
  ScOperator.prodMap (ScOperator.ofConst (LinearMap.toContinuousLinearMap (BuildingData.IsRestr.extPar B e))) (hA.exists_extE hC hB hR N).choose

variable {N}

theorem par_extZ (w : (ZSp δ hC N) 0) : ZSp.par (hA.extZ hC hB hR N 0 w) = BuildingData.IsRestr.extPar B e (ZSp.par w) := rfl

theorem rest_extZ (w : (ZSp δ hC N) 0) : ZSp.rest (hA.extZ hC hB hR N 0 w) = (hA.exists_extE hC hB hR N).choose 0 (ZSp.rest w) := rfl

omit hA in
theorem _root_.SFT.par_add (v w : (ZSp δ hB N) 0) : ZSp.par (v + w) = ZSp.par v + ZSp.par w := rfl
omit hA in
theorem _root_.SFT.rest_add (v w : (ZSp δ hB N) 0) : ZSp.rest (v + w) = ZSp.rest v + ZSp.rest w := rfl

/-- **The restriction of `v + ext(w)`** is the restriction of `v` plus `w`. -/
theorem resZ_add_extZ (hT : C.top = 0) (v : (ZSp δ hB N) 0) (w : (ZSp δ hC N) 0) : hR.resZ hC hB 0 (v + hA.extZ hC hB hR N 0 w) = hR.resZ hC hB 0 v + w := by
  refine ZSp.ext ?_ ?_
  · rw [par_add, IsRestr.resZ, IsRestr.resZ, ZSp.par_mk, ZSp.par_mk, par_add, par_extZ]
    exact hR.resPar_add_extPar hC hT 0 _ _
  · rw [rest_add, IsRestr.resZ, IsRestr.resZ, ZSp.rest_mk, ZSp.rest_mk, rest_add, rest_extZ, map_add]
    refine congrArg _ (EndSystem.ev_injective fun y => ?_)
    rw [hR.ev_compE, (hA.exists_extE hC hB hR N).choose_spec.1]

/-- The restrictions to other parts do not change. -/
theorem resZ_add_extZ_of_disjoint {l₁ : ℕ} (_ : BuildingData.Agree e₁ C₁ B l₁) (hR₁ : C₁.IsRestr B e₁) (hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ) (hT : C₁.top = 0) (hd : Disjoint (range e₁) (range e)) (v : (ZSp δ hB N) 0) (w : (ZSp δ hC N) 0) :
    hR₁.resZ hC₁ hB 0 (v + hA.extZ hC hB hR N 0 w) = hR₁.resZ hC₁ hB 0 v := by
  refine ZSp.ext ?_ ?_
  · rw [IsRestr.resZ, IsRestr.resZ, ZSp.par_mk, ZSp.par_mk, par_add, par_extZ]
    exact IsRestr.resPar_add_extPar_of_disjoint hR₁ hC₁ hT hd 0 _ _
  · rw [IsRestr.resZ, IsRestr.resZ, ZSp.rest_mk, ZSp.rest_mk, rest_add, rest_extZ, map_add]
    refine (congrArg _ (EndSystem.ev_injective fun y => ?_)).trans (add_zero _)
    rw [hR₁.ev_compE, (hA.exists_extE hC hB hR N).choose_spec.2 _ _ _ (disjoint_left.1 hd ⟨y, rfl⟩), map_zero]

/-- **Off `C` the map does not change.** -/
theorem mapOf_add_extZ_off (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v : (ZSp δ hB N) 0) (w : (ZSp δ hC N) 0) {x : (NodedSurface.sigma Y).S} (hx : x ∉ range e) :
    mapOf δ 𝔅 L hB (v + hA.extZ hC hB hR N 0 w) x = mapOf δ 𝔅 L hB v x := by
  rw [mapOf_eq, mapOf_eq, rest_add, map_add, rest_extZ, (hA.exists_extE hC hB hR N).choose_spec.2 _ _ _ hx, add_zero, par_add, par_extZ]
  refine congrArg _ ?_
  by_cases h : ∃ z ∈ B.punct, x ∈ (𝔅.chart z).symm '' closedBall 0 1
  · obtain ⟨z, hz, h1⟩ := h
    obtain ⟨a, rfl⟩ := PEnd.exists_pt hz
    have h2 : a.pt ∉ range e := fun h2 => by
      have h3 : IsPreconnected ((𝔅.chart a.pt).symm '' closedBall 0 1) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝔅.chart a.pt).continuousOn_symm.mono (𝔅.isHolChart (Or.inl hz)).2)
      exact hx (h3.subset_isClopen hR.emb.isClopen_range ⟨_, 𝔅.mem_disc (Or.inl hz), h2⟩ h1)
    have h4 := IsRestr.cst_extPar (e := e) (B := B) (ZSp.par w) a
    have h5 := IsRestr.phase_extPar (e := e) (B := B) (ZSp.par w) a
    rw [PEnd.valAt_off _ h2] at h4 h5
    rw [stdMap_of_mem hB _ h1, stdMap_of_mem hB _ h1]
    simp only [endPart, PEnd.cst_add', PEnd.phase_add', h4, h5, Prod.fst_zero, Prod.snd_zero, add_zero]
  · rw [stdMap_of_notMem _ fun z hz h1 => h ⟨z, hz, h1⟩, stdMap_of_notMem _ fun z hz h1 => h ⟨z, hz, h1⟩]

/-! ## 4. The gluing parameters at the nodal pairs -/

theorem resNode_injective : Injective hA.resNode := fun _ _ h => Subtype.ext (Sym2.map.injective hA.emb.injective (congrArg Subtype.val h))

open Classical in
/-- **The extension of the gluing parameters** by `0`. -/
def extA : (FloorNode C → ℂ) →ₗ[ℝ] (FloorNode B → ℂ) where
  toFun a p := if h : ∃ p', hA.resNode p' = p then a h.choose else 0
  map_add' a a' := funext fun p => by
    by_cases h : ∃ p', hA.resNode p' = p
    · simp only [dif_pos h, Pi.add_apply]
    · simp only [dif_neg h, Pi.add_apply, add_zero]
  map_smul' t a := funext fun p => by
    by_cases h : ∃ p', hA.resNode p' = p
    · simp only [dif_pos h, Pi.smul_apply, RingHom.id_apply]
    · simp only [dif_neg h, Pi.smul_apply, RingHom.id_apply, smul_zero]

theorem extA_resNode (a : FloorNode C → ℂ) (p : FloorNode C) : hA.extA a (hA.resNode p) = a p := by
  have h : ∃ p', hA.resNode p' = hA.resNode p := ⟨p, rfl⟩
  exact (dif_pos h).trans (congrArg a (hA.resNode_injective h.choose_spec))

theorem extA_off (a : FloorNode C → ℂ) {p : FloorNode B} (h : ∀ p', hA.resNode p' ≠ p) : hA.extA a p = 0 := dif_neg fun ⟨p', h'⟩ => h p' h'

/-- A point of the pair off the image. -/
theorem extA_eq_zero (a : FloorNode C → ℂ) {p : FloorNode B} {x : (NodedSurface.sigma Y).S} (hx : x ∈ p.1) (h : x ∉ range e) : hA.extA a p = 0 := hA.extA_off a fun _ h' => by
  subst h'
  obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 hx
  exact h ⟨y, hy⟩

end BuildingData.Agree

end Data

/-! ## 5. The deformation parameters -/

section Def

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

/-- **The deformation parameters of the parts are independent of each other**: for parts with disjoint images, every parameter of one of them is the restriction of a parameter of `B` whose restrictions to the other parts are `0`; it can be chosen linearly. -/
theorem exists_defPar_ext {𝒥 : Type} [Finite 𝒥] {K : 𝒥 → Type} [∀ b, Fintype (K b)] {Z : ∀ b, K b → NodalSurface 0} {G : ∀ b, BuildingData H (NodedSurface.sigma (Z b))} {ε : ∀ b, (NodedSurface.sigma (Z b)).S → (NodedSurface.sigma Y).S}
    {P F : Set (NodedSurface.sigma Y).S} {P' F' : ∀ b, Set (NodedSurface.sigma (Z b)).S} {𝓕 : BuildingFamily B P F} {𝓕' : ∀ b, BuildingFamily (G b) (P' b) (F' b)} {q : ∀ c, (𝓕.S.G c).𝔡.E ≃ₗ[ℂ] (markedPieces B P c).H1}
    {𝔭 : ∀ b, PieceEmbs (ε b)} {lam : ∀ b, 𝓕.DefPar →L[ℂ] (𝓕' b).DefPar} (hl : ∀ b, DefRestr q (𝔭 b) (lam b)) (hi : ∀ b, Injective (ε b)) (hd : ∀ b b' y y', ε b y = ε b' y' → b = b') (b : 𝒥) :
    ∃ σ : (𝓕' b).DefPar →L[ℝ] 𝓕.DefPar, ∀ w, lam b (σ w) = w ∧ ∀ b' ≠ b, lam b' (σ w) = 0 := by
  classical
  have := Fintype.ofFinite 𝒥
  let κ : (Σ b, K b) → I := fun α => (𝔭 α.1).κ α.2
  let f : ∀ α : Σ b, K b, HolEmb (Z α.1 α.2).j (Y (κ α)).j := fun α => (𝔭 α.1).f α.2
  have hcl : ∀ α, IsClosed (range (f α).f) := fun α => (isCompact_range (f α).smooth.continuous).isClosed
  -- forms with one given restriction
  let Ω : ∀ (α : Σ b, K b) (_ : Omega01 (Z α.1 α.2).j) c, Omega01 (Y c).j := fun α A => Function.update 0 (κ α) ((f α).extΩ (hcl α) A)
  have h1 : ∀ α A, (f α).pullΩ (Ω α A (κ α)) = A := fun α A => by
    simp only [Ω, Function.update_self]
    exact HolEmb.pull_extΩ _ _ _
  have h2 : ∀ α A c (x : (Y c).S), (∀ y, (⟨κ α, (f α).f y⟩ : (NodedSurface.sigma Y).S) ≠ ⟨c, x⟩) → (Ω α A c).val x = 0 := fun α A c x hx => by
    by_cases hc : c = κ α
    · subst hc
      simp only [Ω, Function.update_self]
      exact (f α).extΩ_off _ A fun ⟨y, hy⟩ => hx y (congrArg (Sigma.mk (κ α)) hy)
    · simp only [Ω, Function.update_of_ne hc]; rfl
  have h3 : ∀ α α' A, α' ≠ α → (f α').pullΩ (Ω α A (κ α')) = 0 := fun α α' A hne => Omega01.ext fun x v => by
    rw [(f α').pullΩ_eq_zero (h2 α A _ _ fun y hy => hne ?_)]; · rfl
    have h4 : ε α.1 ⟨α.2, y⟩ = ε α'.1 ⟨α'.2, x⟩ := ((𝔭 α.1).spec _ _).trans (hy.trans ((𝔭 α'.1).spec _ _).symm)
    obtain ⟨a, c⟩ := α
    obtain ⟨a', c'⟩ := α'
    obtain rfl := hd _ _ _ _ h4
    have h5 := congrArg Sigma.fst (hi _ h4)
    simp only at h5
    rw [h5]
  choose hZ q' hq' using fun b => (hl b).coh
  have hsurj : Surjective (LinearMap.pi fun b => (lam b).toLinearMap : 𝓕.DefPar →ₗ[ℂ] ∀ b, (𝓕' b).DefPar) := fun u => by
    choose A hA using fun α : Σ b, K b => Submodule.mkQ_surjective _ (q' α.1 α.2 (u α.1 α.2))
    let S : ∀ c, Omega01 (Y c).j := fun c => ∑ α, Ω α (A α) c
    have hS : ∀ α, (f α).pullΩ (S (κ α)) = A α := fun α => by
      rw [map_sum]
      exact (Finset.sum_eq_single (f := fun α' => (f α).pullΩ (Ω α' (A α') (κ α))) α (fun α' _ h => h3 α' α _ h.symm) fun h => absurd (Finset.mem_univ α) h).trans (h1 α _)
    refine ⟨fun c => (q c).symm (General.H1.mk _ _ (S c)), funext fun b => funext fun c' => (q' b c').injective ?_⟩
    refine (hq' b c' _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (General.H1.mk _ _) (hS ⟨b, c'⟩)).trans (hA ⟨b, c'⟩)
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.2 hsurj)
  let s : (𝓕' b).DefPar →ₗ[ℝ] 𝓕.DefPar := (g.comp (LinearMap.single ℂ (fun b => (𝓕' b).DefPar) b)).restrictScalars ℝ
  have hs : ∀ w b', lam b' (s w) = (Pi.single b w : ∀ b, (𝓕' b).DefPar) b' := fun w b' => congrFun (LinearMap.congr_fun hg (Pi.single b w)) b'
  exact ⟨LinearMap.toContinuousLinearMap s, fun w => ⟨(hs w b).trans (Pi.single_eq_same _ _), fun b' h => (hs w b').trans (Pi.single_eq_of_ne h _)⟩⟩

end Def

end SFT
