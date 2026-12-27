import SFT.Orientation.CentreRead
import SFT.Orientation.FillGlue
import SFT.Orientation.FillShift
import SFT.Orientation.ColumnChange

/-!
# The space `Lin (f, x)` in a parametrization by a retract

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7, 6.2.1 and 6.6.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

`CentreRead` reads `Lin (f, x)` in a parametrization of the base near `φ(x)` by a relatively open subset of a partial quadrant. Near a building with several floors the parameter space is a retract, and the point `x` need not be the centre of the parametrization. Here the parametrization `g` is
defined on the retract `r(U)` of a strong bundle retraction `R(u, η) = (r(u), ρ(u) η)`, and the fibre `K_{g(u)}` is identified with the image of `ρ(u)`.

* `ChartPoint.Reads`: an operator `T : X₁ → Y₁` together with isomorphisms `T_zO ≅ X₁`, `K_z ≅ Y₁` which take `Lin (f, x)` to operators equal to `T` up to compact operators; `Reads.toOrx`: the orientation of `DET (f, x)` given by an orientation of `T`.
* **`Reads.toOrx_eq_toOrx_iff`**: two readings `(T, o)`, `(T', o')` at one point give the same orientation of `DET (f, x)` if and only if `o'` is the image of `o` under the gluing map of the isomorphisms `X₁ ≅ X₁'`, `Y₁ ≅ Y₁'` given by the transition maps of the charts.
* `RetractParam`: a parametrization by a retract; `RetractParam.tan : T_zO ≅ range Dr(c)`, `RetractParam.fibre : K_z ≅ range ρ(c)`.
* **`RetractParam.isCompact_sub`**: for `L ∈ Lin (f, x)` the operator `L`, read in these isomorphisms, differs by a compact operator from the derivative at `c` of `u ↦ A(r u) f̂(g(r u))`.
* **`RetractParam.reads_resOp`**: the restriction of the linearized filled section to the tangent space of the retract is a reading.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open Polyfold Polyfold.StrongRetr

noncomputable section

namespace SFT

universe u v

open SFT.Orientation

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {f : X → Y} {x : X}

/-! ## 1. Readings of `Lin (f, x)` -/

section Reads

variable {X₁ Y₁ X₂ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]

/-- **A reading of `Lin (f, x)`**: isomorphisms of `T_zO` and `K_z` which take every operator of `Lin (f, x)` to an operator equal to `T` up to a compact operator. -/
def Reads (p : ChartPoint B x) (hf : B.IsScFredholmSection f) (a : ↥p.T ≃L[ℝ] X₁) (b : ↥p.K ≃L[ℝ] Y₁) (T : FredholmOp X₁ Y₁) : Prop :=
  ∀ (L : ↥p.T →L[ℝ] ↥p.K) (hL : L ∈ p.linSet f), Orientation.Near a b ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ T

namespace Reads

variable {p p' : ChartPoint B x} {hf : B.IsScFredholmSection f} {a : ↥p.T ≃L[ℝ] X₁} {b : ↥p.K ≃L[ℝ] Y₁} {T : FredholmOp X₁ Y₁} {a' : ↥p'.T ≃L[ℝ] X₂} {b' : ↥p'.K ≃L[ℝ] Y₂} {T' : FredholmOp X₂ Y₂}

/-- An orientation of `DET (f, x)` read as an orientation of `T`. -/
def readOr (h : Reads p hf a b T) {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) : p.Or f hf ≃ Orientation.Or T :=
  (show p.Or f hf ≃ Orientation.Or ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ from p.orEquivRay hf hL).trans (Equiv.ofBijective (glue (h L hL)) (ChartParam.glue_bijective _))

/-- **The choice of `L` does not matter.** -/
theorem readOr_apply (h : Reads p hf a b T) {L L' : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) (hL' : L' ∈ p.linSet f) (o : p.Or f hf) : h.readOr hL o = glue (h L' hL') (o ⟨L', hL'⟩) := by
  have k : Cpt ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ ⟨L', p.isFredholm_of_mem_linSet hf L' hL'⟩ := (p.isScPlusOp_sub_of_mem_linSet hf hL' hL).isCompactOperator
  rw [← ChartParam.tr_linSet hf o hL hL' k]
  change glue _ (o ⟨L, hL⟩) = _
  have n : Orientation.Near (ContinuousLinearEquiv.refl ℝ ↥p.T) (ContinuousLinearEquiv.refl ℝ ↥p.K) ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ ⟨L', p.isFredholm_of_mem_linSet hf L' hL'⟩ := k
  have e1 : tr k (show Orientation.Or ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ from o ⟨L, hL⟩) = glue n (o ⟨L, hL⟩) := ((glue_eq n (fun _ => rfl) k _).trans (congrArg (tr k) (conjOr_refl _ _))).symm
  rw [e1]
  exact ((glue_glue n (h L' hL') (h L hL) _).trans (glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _)).symm

/-- **The orientation of `DET (f, x)` given by an orientation of `T`**, in the chosen chart at `x`. -/
def toOrx (h : Reads p hf a b T) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) (o : Orientation.Or T) : Orx f hf x hx :=
  p.orTransfer (chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hx) hf hx ((h.readOr (p.linSet_nonempty hf hx hs).choose_spec).symm o)

/-- **It is given by its value at any `L ∈ Lin (f, x)`.** -/
theorem toOrx_eq_iff (h : Reads p hf a b T) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) (o : Orientation.Or T) (r : p.Or f hf) {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) :
    h.toOrx hx hs o = p.orTransfer (chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hx) hf hx r ↔ glue (h L hL) (r ⟨L, hL⟩) = o := by
  rw [toOrx, (p.orTransfer _ hf hx).injective.eq_iff, Equiv.symm_apply_eq, h.readOr_apply _ hL r]
  exact eq_comm

theorem toOrx_bijective (h : Reads p hf a b T) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) : Bijective (h.toOrx hx hs) :=
  (p.orTransfer _ hf hx).bijective.comp (Equiv.bijective _)

/-- The reading of an orientation of `DET (f, x)`. -/
def ofOrx (h : Reads p hf a b T) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) (r : Orx f hf x hx) : Orientation.Or T := (Equiv.ofBijective _ (h.toOrx_bijective hx hs)).symm r

theorem toOrx_ofOrx (h : Reads p hf a b T) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) (r : Orx f hf x hx) : h.toOrx hx hs (h.ofOrx hx hs r) = r := (Equiv.ofBijective _ (h.toOrx_bijective hx hs)).apply_symm_apply r

theorem ofOrx_toOrx (h : Reads p hf a b T) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) (o : Orientation.Or T) : h.ofOrx hx hs (h.toOrx hx hs o) = o := (Equiv.ofBijective _ (h.toOrx_bijective hx hs)).symm_apply_apply o

variable (a a') in
/-- The isomorphism of the domains of two readings, given by the transition map of the charts. -/
def tanChange : X₁ ≃L[ℝ] X₂ := a.symm.trans ((p.transferT p').trans a')

variable (b b') in
/-- The isomorphism of the targets of two readings. -/
def fibreChange : Y₁ ≃L[ℝ] Y₂ := b.symm.trans ((p.transferK p').trans b')

/-- **Two readings at one point** differ by the transition maps and a compact operator. -/
theorem near_change (h : Reads p hf a b T) (h' : Reads p' hf a' b' T') (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) : Orientation.Near (tanChange a a') (fibreChange b b') T T' := by
  obtain ⟨L, hL⟩ := p.linSet_nonempty hf hx hs
  have n : Orientation.Near (p.transferT p') (p.transferK p') ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ ⟨_, p'.isFredholm_of_mem_linSet hf _ (p.conj_mem_linSet p' hf hx hL)⟩ := near_of_eq (p.transfer_conj_apply p' L)
  exact (h L hL).symm.trans (n.trans (h' _ (p.conj_mem_linSet p' hf hx hL)))

/-- **Two readings of the same orientation of `DET (f, x)`**: `o` and `o'` give the same orientation if and only if the transition maps take `o` to `o'`. -/
theorem toOrx_eq_toOrx_iff (h : Reads p hf a b T) (h' : Reads p' hf a' b' T') (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) (o : Orientation.Or T) (o' : Orientation.Or T') :
    h.toOrx hx hs o = h'.toOrx hx hs o' ↔ glue (h.near_change h' hx hs) o = o' := by
  obtain ⟨L, hL⟩ := p.linSet_nonempty hf hx hs
  set c := chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hx with hc
  have hL' := p.conj_mem_linSet p' hf hx hL
  have n : Orientation.Near (p.transferT p') (p.transferK p') ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ ⟨_, p'.isFredholm_of_mem_linSet hf _ hL'⟩ := near_of_eq (p.transfer_conj_apply p' L)
  -- `o` as an orientation of `DET (f, x)`
  obtain ⟨r, hr⟩ := (p.orTransfer c hf hx).surjective (h.toOrx hx hs o)
  have h1 : glue (h L hL) (r ⟨L, hL⟩) = o := (h.toOrx_eq_iff hx hs o r hL).1 hr.symm
  have h2 : p'.orTransfer c hf hx (p.orTransfer p' hf hx r) = h.toOrx hx hs o := by
    rw [← hr, ← p.orTransfer_trans p' c hf hx]; rfl
  have h3 : p.orTransfer p' hf hx r ⟨_, hL'⟩ = glue n (r ⟨L, hL⟩) := (p.orTransfer_apply p' hf hx r hL).trans (glue_eq_conjOr n (p.transfer_conj_apply p' L) _).symm
  have h4 : glue (h' _ hL') (p.orTransfer p' hf hx r ⟨_, hL'⟩) = glue (h.near_change h' hx hs) o := by
    refine (congrArg (glue (h' _ hL')) h3).trans ((glue_glue n (h' _ hL') (n.trans (h' _ hL')) _).trans ?_)
    refine Eq.trans ?_ (congrArg (glue (h.near_change h' hx hs)) h1)
    refine Eq.trans ?_ (glue_glue (h L hL) (h.near_change h' hx hs) ((h L hL).trans (h.near_change h' hx hs)) _).symm
    refine glue_congr _ _ (fun v => ?_) (fun v => ?_) _
    · change _ = a' (p.transferT p' (a.symm (a v))); rw [a.symm_apply_apply]; rfl
    · change _ = b' (p.transferK p' (b.symm (b v))); rw [b.symm_apply_apply]; rfl
  rw [← h4, ← h2, ← h'.toOrx_eq_iff hx hs o' _ hL']
  exact eq_comm

end Reads

/-- The reading in a parametrization by a quadrant. -/
theorem ChartParam.reads {p : ChartPoint B x} {G F' : ScBanach} {C : Set (G 0)} (M : ChartParam p G F' C) (hf : B.IsScFredholmSection f) {T : FredholmOp (G 0) (F' 0)} (h : IsCompactOperator (T.1 - M.lin f)) : Reads p hf M.tan M.fibre T :=
  fun _ hL => M.near hf hL h

theorem ChartParam.reads_toOrx {p : ChartPoint B x} {G F' : ScBanach} {C : Set (G 0)} (M : ChartParam p G F' C) (hf : B.IsScFredholmSection f) {T : FredholmOp (G 0) (F' 0)} (h : IsCompactOperator (T.1 - M.lin f)) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough)
    (o : Orientation.Or T) : (M.reads hf h).toOrx hx hs o = M.toOrx hf hx hs h o := rfl

end Reads

/-! ## 2. Parametrizations by a retract -/

/-- **A parametrization of the model near the point by a retract**: `R(u, η) = (r(u), ρ(u) η)` is a strong bundle retraction over a relatively open subset `U` of a partial quadrant of `G`, `g` maps `r(U)` bijectively onto a neighbourhood of `φ(x)` in the model, and `A(u)` maps the fibre over `g(u)` to the image of `ρ(u)`. -/
structure RetractParam (p : ChartPoint B x) (G F' : ScBanach) (C : Set (G 0)) where
  U : Set (G 0)
  R : G 0 × F' 0 → G 0 × F' 0
  relOpen : IsRelOpenInQuadrant G C U
  ret : IsStrongBundleRetraction (E := G) (F := F') U R
  cen : G 1
  cen_mem : G.toBase 1 cen ∈ r R '' U
  g : G 0 → p.c.φ.model.E 0
  smooth_g : IsScSmooth (E := G) (F := p.c.φ.model.E) U (g ∘ r R)
  maps_g : ∀ u ∈ r R '' U, g u ∈ p.c.φ.model.O
  g_cen : g (G.toBase 1 cen) = p.c.φ x
  N : Set (p.c.φ.model.E 0)
  isOpen_N : IsOpen N
  g_mem_N : ∀ u ∈ r R '' U, g u ∈ N
  inv : p.c.φ.model.E 0 → G 0
  smooth_inv : IsScSmooth (E := p.c.φ.model.E) (F := G) (p.c.U ∩ r p.c.R ⁻¹' N) (inv ∘ r p.c.R)
  inv_g : ∀ u ∈ r R '' U, inv (g u) = u
  g_inv : ∀ w ∈ p.c.φ.model.O ∩ N, inv w ∈ r R '' U ∧ g (inv w) = w
  A : G 0 → p.c.F 0 →L[ℝ] F' 0
  smooth_A : ScFibMap (E := G) (F := p.c.F) (F' := F') U fun u => A (r R u)
  Bc : F' 0 →L[ℝ] p.c.F 0
  A_mem : ∀ k ∈ p.K, ρ R (G.toBase 1 cen) (A (G.toBase 1 cen) k) = A (G.toBase 1 cen) k
  Bc_mem : ∀ η, ρ R (G.toBase 1 cen) η = η → Bc η ∈ p.K
  Bc_A : ∀ k ∈ p.K, Bc (A (G.toBase 1 cen) k) = k
  A_Bc : ∀ η, ρ R (G.toBase 1 cen) η = η → A (G.toBase 1 cen) (Bc η) = η

namespace RetractParam

variable {p : ChartPoint B x} {G F' : ScBanach} {C : Set (G 0)} (M : RetractParam p G F' C)

lemma cen_memU : G.toBase 1 M.cen ∈ M.U := mem_U_of_mem_O M.ret M.cen_mem

lemma r_cen : r M.R (G.toBase 1 M.cen) = G.toBase 1 M.cen := r_eq_self M.ret M.cen_mem

/-- The parametrization composed with the retraction. -/
def gr : G 0 → p.c.φ.model.E 0 := M.g ∘ r M.R

lemma gr_cen : M.gr (G.toBase 1 M.cen) = p.c.φ x := by change M.g (r M.R _) = _; rw [M.r_cen, M.g_cen]

lemma smooth_gr : IsScSmooth (E := G) (F := p.c.φ.model.E) M.U M.gr := M.smooth_g

lemma maps_gr {u : G 0} (hu : u ∈ M.U) : M.gr u ∈ p.c.φ.model.O := M.maps_g _ (mem_image_of_mem _ hu)

lemma r_gr {u : G 0} (hu : u ∈ M.U) : r p.c.R (M.gr u) = M.gr u := r_eq_self p.c.isRetraction (p.c.r_image ▸ M.maps_gr hu)

lemma levelMap_gr : levelMap (E := G) (F := p.c.φ.model.E) M.gr 1 M.cen = p.z := levelMap_eq_of_toBase_eq (p.toBase_z.trans M.gr_cen.symm)

lemma maps_U : MapsTo M.gr M.U p.c.U := fun _ hu => mem_U_of_mem_O p.c.isRetraction (p.c.r_image ▸ M.maps_gr hu)

lemma relOpen_N : IsRelOpenInQuadrant p.c.φ.model.E p.c.φ.model.C (p.c.U ∩ r p.c.R ⁻¹' M.N) := (p.c.isRetraction.baseRetraction p.c.relOpen).relOpen_inter_preimage M.isOpen_N

lemma maps_N : MapsTo M.gr M.U (p.c.U ∩ r p.c.R ⁻¹' M.N) := fun u hu => ⟨M.maps_U hu, by change r p.c.R (M.gr u) ∈ M.N; rw [M.r_gr hu]; exact M.g_mem_N _ (mem_image_of_mem _ hu)⟩

/-- The projection `Dr(c)` onto the tangent space of the retract. -/
def dr : G 0 →L[ℝ] G 0 := scDeriv (E := G) (F := G) M.U (r M.R) M.cen

/-- The projection `ρ(c)` onto the fibre. -/
def dq : F' 0 →L[ℝ] F' 0 := ρCLM M.ret M.cen_memU

theorem dr_idem (v : G 0) : M.dr (M.dr v) = M.dr v := scDeriv_r_idem_at M.relOpen M.ret M.cen_mem v

theorem dq_idem (y : F' 0) : M.dq (M.dq y) = M.dq y := ρ_ρ M.ret M.cen_mem y

instance : CompleteSpace (rangeS M.dr) := (isClosed_range_of_idem M.dr M.dr_idem).completeSpace_coe
instance : CompleteSpace (rangeS M.dq) := (isClosed_range_of_idem M.dq M.dq_idem).completeSpace_coe

theorem dr_eq_of_mem {v : G 0} (hv : v ∈ rangeS M.dr) : M.dr v = v := by obtain ⟨w, rfl⟩ := hv; exact M.dr_idem w
theorem dq_eq_of_mem {y : F' 0} (hy : y ∈ rangeS M.dq) : M.dq y = y := by obtain ⟨w, rfl⟩ := hy; exact M.dq_idem w

/-- The derivative of the parametrization at the centre. -/
def Dg : G 0 →L[ℝ] p.c.φ.model.E 0 := scDeriv (E := G) (F := p.c.φ.model.E) M.U M.gr M.cen

/-- The derivative of the inverse. -/
def Di : p.c.φ.model.E 0 →L[ℝ] G 0 := scDeriv (E := p.c.φ.model.E) (F := G) (p.c.U ∩ r p.c.R ⁻¹' M.N) (M.inv ∘ r p.c.R) p.z

lemma cen_lvl : M.cen ∈ G.lvlSet M.U 1 := M.cen_memU

lemma z_lvl : p.z ∈ p.c.φ.model.E.lvlSet (p.c.U ∩ r p.c.R ⁻¹' M.N) 1 := by
  have h := M.maps_N M.cen_memU
  rw [M.gr_cen, ← p.toBase_z] at h
  exact h

lemma smooth_r : IsScSmooth (E := G) (F := G) M.U (r M.R) := r_isScSmooth M.relOpen M.ret

lemma maps_r : MapsTo (r M.R) M.U M.U := fun _ hu => r_mem M.ret hu

lemma levelMap_r : levelMap (E := G) (F := G) (r M.R) 1 M.cen = M.cen := levelMap_eq_of_toBase_eq M.r_cen.symm

/-- The derivative at the centre of a map which factors through the retraction factors through `Dr(c)`. -/
lemma scDeriv_dr {F₂ : ScBanach} {t : G 0 → F₂ 0} (ht : IsScSmooth (E := G) (F := F₂) M.U t) (h : ∀ u ∈ M.U, t (r M.R u) = t u) (q : G 0) : scDeriv (E := G) (F := F₂) M.U t M.cen (M.dr q) = scDeriv (E := G) (F := F₂) M.U t M.cen q := by
  have h1 := scDeriv_comp_apply' (G := F₂) M.relOpen M.relOpen M.smooth_r.isSc1 ht.isSc1 M.maps_r M.cen_lvl q
  rw [M.levelMap_r] at h1
  refine h1.trans ?_
  have h2 : IsSc1 M.U (t ∘ r M.R) := (IsScSmooth.comp M.relOpen.isScDomain M.relOpen.isScDomain ht M.smooth_r M.maps_r).isSc1
  exact congrArg (fun T : G 0 →L[ℝ] F₂ 0 => T q) (scDeriv_eq_of_eqOn_relOpen M.relOpen h2 ht.isSc1 subset_rfl subset_rfl h M.cen_lvl)

theorem Dg_dr (q : G 0) : M.Dg (M.dr q) = M.Dg q := M.scDeriv_dr M.smooth_gr (fun u hu => congrArg M.g (r_r M.ret hu)) q

theorem Dg_mem (q : G 0) : M.Dg q ∈ p.T := by
  refine ⟨M.Dg q, ?_⟩
  have h1 := scDeriv_comp_apply' (G := p.c.φ.model.E) M.relOpen p.c.relOpen M.smooth_gr.isSc1 (r_isScSmooth p.c.relOpen p.c.isRetraction).isSc1 M.maps_U M.cen_lvl q
  rw [M.levelMap_gr] at h1
  refine h1.trans ?_
  have h2 : IsSc1 M.U (r p.c.R ∘ M.gr) := (IsScSmooth.comp M.relOpen.isScDomain p.c.relOpen.isScDomain (r_isScSmooth p.c.relOpen p.c.isRetraction) M.smooth_gr M.maps_U).isSc1
  exact congrArg (fun T : G 0 →L[ℝ] p.c.φ.model.E 0 => T q) (scDeriv_eq_of_eqOn_relOpen M.relOpen h2 M.smooth_gr.isSc1 subset_rfl subset_rfl (fun u hu => M.r_gr hu) M.cen_lvl)

theorem Di_Dg (q : G 0) : M.Di (M.Dg q) = M.dr q := by
  have h1 := scDeriv_comp_apply' (G := G) M.relOpen M.relOpen_N M.smooth_gr.isSc1 M.smooth_inv.isSc1 M.maps_N M.cen_lvl q
  rw [M.levelMap_gr] at h1
  refine h1.trans ?_
  have h2 : IsSc1 (F := G) M.U ((M.inv ∘ r p.c.R) ∘ M.gr) := (IsScSmooth.comp M.relOpen.isScDomain M.relOpen_N.isScDomain M.smooth_inv M.smooth_gr M.maps_N).isSc1
  exact congrArg (fun T : G 0 →L[ℝ] G 0 => T q) (scDeriv_eq_of_eqOn_relOpen M.relOpen h2 M.smooth_r.isSc1 subset_rfl subset_rfl (fun u hu => by
    change M.inv (r p.c.R (M.gr u)) = r M.R u
    rw [M.r_gr hu]; exact M.inv_g _ (mem_image_of_mem _ hu)) M.cen_lvl)

lemma maps_inv : MapsTo (M.inv ∘ r p.c.R) (p.c.U ∩ r p.c.R ⁻¹' M.N) M.U := fun u hu => mem_U_of_mem_O M.ret (M.g_inv _ ⟨p.c.r_mem_O hu.1, hu.2⟩).1

lemma levelMap_inv : levelMap (E := p.c.φ.model.E) (F := G) (M.inv ∘ r p.c.R) 1 p.z = M.cen := levelMap_eq_of_toBase_eq (by
  change _ = M.inv (r p.c.R _)
  rw [p.toBase_z, ← M.gr_cen, M.r_gr M.cen_memU]
  change _ = M.inv (M.g (r M.R _))
  rw [M.r_cen, M.inv_g _ M.cen_mem])

theorem Di_mem (v : p.c.φ.model.E 0) : M.Di v ∈ rangeS M.dr := by
  refine ⟨M.Di v, ?_⟩
  have h1 := scDeriv_comp_apply' (G := G) M.relOpen_N M.relOpen M.smooth_inv.isSc1 M.smooth_r.isSc1 M.maps_inv M.z_lvl v
  rw [M.levelMap_inv] at h1
  refine h1.trans ?_
  have h2 : IsSc1 (F := G) (p.c.U ∩ r p.c.R ⁻¹' M.N) (r M.R ∘ (M.inv ∘ r p.c.R)) := (IsScSmooth.comp M.relOpen_N.isScDomain M.relOpen.isScDomain M.smooth_r M.smooth_inv M.maps_inv).isSc1
  exact congrArg (fun T : p.c.φ.model.E 0 →L[ℝ] G 0 => T v) (scDeriv_eq_of_eqOn_relOpen M.relOpen_N h2 M.smooth_inv.isSc1 subset_rfl subset_rfl (fun u hu => r_eq_self M.ret (M.g_inv _ ⟨p.c.r_mem_O hu.1, hu.2⟩).1) M.z_lvl)

theorem Dg_Di {v : p.c.φ.model.E 0} (hv : v ∈ p.T) : M.Dg (M.Di v) = v := by
  have h1 := scDeriv_comp_apply' (G := p.c.φ.model.E) M.relOpen_N M.relOpen M.smooth_inv.isSc1 M.smooth_gr.isSc1 M.maps_inv M.z_lvl v
  rw [M.levelMap_inv] at h1
  refine h1.trans ?_
  have h2 : IsSc1 (p.c.U ∩ r p.c.R ⁻¹' M.N) (M.gr ∘ (M.inv ∘ r p.c.R)) := (IsScSmooth.comp M.relOpen_N.isScDomain M.relOpen.isScDomain M.smooth_gr M.smooth_inv M.maps_inv).isSc1
  have h3 := scDeriv_eq_of_eqOn_relOpen M.relOpen_N h2 (r_isScSmooth p.c.relOpen p.c.isRetraction).isSc1 subset_rfl inter_subset_left (fun u hu => by
    have h4 := M.g_inv _ ⟨p.c.r_mem_O hu.1, hu.2⟩
    change M.g (r M.R (M.inv (r p.c.R u))) = r p.c.R u
    rw [r_eq_self M.ret h4.1, h4.2]) M.z_lvl
  rw [h3]
  obtain ⟨w, rfl⟩ := hv
  exact scDeriv_r_idem_at p.c.relOpen p.c.isRetraction p.mem_O w

/-- **The isomorphism `T_zO ≅ range Dr(c)`**; its inverse is the derivative of the parametrization. -/
def tan : ↥p.T ≃L[ℝ] rangeS M.dr := ContinuousLinearEquiv.equivOfInverse ((M.Di.codRestrict (rangeS M.dr) M.Di_mem).comp p.T.subtypeL) ((M.Dg.codRestrict p.T M.Dg_mem).comp (rangeS M.dr).subtypeL)
  (fun v => Subtype.ext (M.Dg_Di v.2)) fun q => Subtype.ext ((M.Di_Dg _).trans (M.dr_eq_of_mem q.2))

/-- **The isomorphism `K_z ≅ range ρ(c)`.** -/
def fibre : ↥p.K ≃L[ℝ] rangeS M.dq := ContinuousLinearEquiv.equivOfInverse
  (((M.A (G.toBase 1 M.cen)).comp p.K.subtypeL).codRestrict (rangeS M.dq) fun k => ⟨M.A _ k, M.A_mem _ k.2⟩) ((M.Bc.comp (rangeS M.dq).subtypeL).codRestrict p.K fun η => M.Bc_mem _ (M.dq_eq_of_mem η.2))
  (fun k => Subtype.ext (M.Bc_A _ k.2)) fun η => Subtype.ext (M.A_Bc _ (M.dq_eq_of_mem η.2))

theorem tan_symm_apply (q : rangeS M.dr) : ((M.tan.symm q : ↥p.T) : p.c.φ.model.E 0) = M.Dg q := rfl
theorem tan_apply (v : ↥p.T) : (M.tan v : G 0) = M.Di v := rfl
theorem fibre_apply (k : ↥p.K) : (M.fibre k : F' 0) = M.A (G.toBase 1 M.cen) k := rfl

/-! ## 3. The derivative of the section -/

/-- The section in the parametrization, composed with the retraction. -/
def sect (f : X → Y) (u : G 0) : F' 0 := M.A (r M.R u) (p.c.principal f (M.gr u))

lemma isScSmooth_apply {t : G 0 → p.c.F 0} (ht : IsScSmooth (E := G) (F := p.c.F) M.U t) : IsScSmooth (E := G) (F := F') M.U fun u => M.A (r M.R u) (t u) :=
  IsScSmooth.comp (f := scPair (E := G) (F := G) (G := p.c.F) id t) M.relOpen.isScDomain (M.relOpen.prod_univ p.c.F).isScDomain M.smooth_A.zero ((isScSmooth_id M.relOpen.isScDomain).scPair M.relOpen.isScDomain ht) fun _ hu => ⟨hu, mem_univ _⟩

lemma isScSmooth_principal (hf : B.IsScSmoothSection f) : IsScSmooth (E := G) (F := p.c.F) M.U fun u => p.c.principal f (M.gr u) :=
  (IsScSmooth.comp M.relOpen.isScDomain p.c.relOpen.isScDomain (ChartParam.isScSmooth_principal_r hf) M.smooth_gr M.maps_U).congr M.relOpen.isScDomain fun u hu => by
    change p.c.principal f (r p.c.R (M.gr u)) = _; rw [M.r_gr hu]

theorem isScSmooth_sect (hf : B.IsScSmoothSection f) : IsScSmooth (E := G) (F := F') M.U (M.sect f) := M.isScSmooth_apply (M.isScSmooth_principal hf)

/-- **The derivative of the section at the centre**, in the parametrization. -/
def lin (f : X → Y) : G 0 →L[ℝ] F' 0 := scDeriv (E := G) (F := F') M.U (M.sect f) M.cen

/-- At a zero of `t` the derivative of `A(r u) t(u)` is `A Dt`. -/
lemma scDeriv_apply_zero {t : G 0 → p.c.F 0} (ht : IsScSmooth (E := G) (F := p.c.F) M.U t) (h0 : t (G.toBase 1 M.cen) = 0) (q : G 0) :
    scDeriv (E := G) (F := F') M.U (fun u => M.A (r M.R u) (t u)) M.cen q = M.A (G.toBase 1 M.cen) (scDeriv (E := G) (F := p.c.F) M.U t M.cen q) := by
  have hp : IsSc1 (F := G.prod p.c.F) M.U (scPair (E := G) (F := G) (G := p.c.F) id t) := ((isScSmooth_id M.relOpen.isScDomain).scPair M.relOpen.isScDomain ht).isSc1
  have h1 := scDeriv_comp_apply' (G := F') M.relOpen (M.relOpen.prod_univ p.c.F) hp M.smooth_A.zero.isSc1 (fun _ hu => ⟨hu, mem_univ _⟩) M.cen_lvl q
  have h2 : levelMap (E := G) (F := G.prod p.c.F) (scPair (E := G) (F := G) (G := p.c.F) id t) 1 M.cen = ((M.cen, 0) : (G.prod p.c.F) 1) := levelMap_eq_of_toBase_eq (by
    rw [ScBanach.prod_toBase, map_zero]; exact Prod.ext rfl h0.symm)
  rw [h2, scDeriv_scPair M.relOpen (isScSmooth_id M.relOpen.isScDomain).isSc1 ht.isSc1 M.cen_lvl, ContinuousLinearMap.prod_apply,
    scDeriv_fiber_of_vanishing M.relOpen M.smooth_A.zero.isSc1 M.cen_lvl (fun u hu => ⟨hu, mem_univ _⟩) (fun k => ⟨M.cen_memU, mem_univ _⟩) (fun u _ => map_zero _) (M.A (G.toBase 1 M.cen)) fun k => congrArg (fun q => M.A q k) M.r_cen] at h1
  exact h1.symm

/-- **The operators of `Lin (f, x)` in the parametrization** are the derivative of the section up to compact operators. -/
theorem isCompact_sub (hf : B.IsScSmoothSection f) {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) :
    IsCompactOperator ((M.lin f ∘L (rangeS M.dr).subtypeL) ∘L (M.tan : ↥p.T →L[ℝ] rangeS M.dr) - (rangeS M.dq).subtypeL ∘L (M.fibre : ↥p.K →L[ℝ] rangeS M.dq) ∘L L) := by
  obtain ⟨s, hs, hx, a, ha, hL⟩ := hL
  have hfs := hf.sectionAdd hs
  set t : G 0 → p.c.F 0 := fun u => p.c.principal (sectionAdd P f s) (M.gr u) with ht
  have t1 : IsScSmooth (E := G) (F := p.c.F) M.U t := M.isScSmooth_principal hfs
  have t0 : t (G.toBase 1 M.cen) = 0 := by rw [ht]; change p.c.principal _ (M.gr _) = 0; rw [M.gr_cen]; exact (p.c.isZeroAt_iff hfs.1 p.mem_source).1 hx
  -- the sc⁺-section
  have hlift : IsScSmooth (F := p.c.F.shift) p.c.U (p.c.principalLift s ∘ r p.c.R) :=
    (((hs.isScSmoothRetractMap_one p.isChart).comp_isScSmooth (p.c.isRetraction.baseRetraction p.c.relOpen) p.c.base_retract).snd p.c.relOpen.isScDomain).congr p.c.relOpen.isScDomain fun _ _ => rfl
  have l1 : IsScSmooth (E := G) (F := p.c.F.shift) M.U ((p.c.principalLift s ∘ r p.c.R) ∘ M.gr) := IsScSmooth.comp M.relOpen.isScDomain p.c.relOpen.isScDomain hlift M.smooth_gr M.maps_U
  obtain ⟨A₁, a1, a2⟩ := M.smooth_A.one
  have l2 : IsScSmooth (E := G) (F := F'.shift) M.U fun u => A₁ (u, (p.c.principalLift s ∘ r p.c.R) (M.gr u)) :=
    IsScSmooth.comp (f := scPair (E := G) (F := G) (G := p.c.F.shift) id ((p.c.principalLift s ∘ r p.c.R) ∘ M.gr)) M.relOpen.isScDomain (M.relOpen.prod_univ p.c.F.shift).isScDomain a1 ((isScSmooth_id M.relOpen.isScDomain).scPair M.relOpen.isScDomain l1)
      fun _ hu => ⟨hu, mem_univ _⟩
  have hsum := scDeriv_add_toBase_one_apply M.relOpen (g := M.sect f) (g' := fun u => M.A (r M.R u) (t u)) (h := fun u => A₁ (u, (p.c.principalLift s ∘ r p.c.R) (M.gr u))) (M.isScSmooth_sect hf).isSc1 (M.isScSmooth_apply t1).isSc1 l2.isSc1
    (fun u hu => by
      have hO := M.maps_gr hu
      rw [a2 u hu, Function.comp_apply, M.r_gr hu, hs.toBase_principalLift p.isChart hO, sect, ← map_add, ← p.c.principal_sectionAdd hf.1 hs.1 hO]) M.cen_lvl
  set K₁ : G 0 →L[ℝ] F' 0 := (F'.toBase 1).comp (scDeriv (E := G) (F := F'.shift) M.U (fun u => A₁ (u, (p.c.principalLift s ∘ r p.c.R) (M.gr u))) M.cen) with hK₁
  have k1 : IsCompactOperator K₁ := ((F'.incl_isCompactOperator 0).clm_comp (F'.toBase 0)).comp_clm _
  have k2 : IsCompactOperator (((rangeS M.dq).subtypeL ∘L (M.fibre : ↥p.K →L[ℝ] rangeS M.dq)) ∘L a) := ha.isCompactOperator.clm_comp ((rangeS M.dq).subtypeL ∘L (M.fibre : ↥p.K →L[ℝ] rangeS M.dq))
  have e : (M.lin f ∘L (rangeS M.dr).subtypeL) ∘L (M.tan : ↥p.T →L[ℝ] rangeS M.dr) - (rangeS M.dq).subtypeL ∘L (M.fibre : ↥p.K →L[ℝ] rangeS M.dq) ∘L L =
      -((K₁ ∘L (rangeS M.dr).subtypeL) ∘L (M.tan : ↥p.T →L[ℝ] rangeS M.dr) + ((rangeS M.dq).subtypeL ∘L (M.fibre : ↥p.K →L[ℝ] rangeS M.dq)) ∘L a) := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨q, rfl⟩ := M.tan.symm.surjective v
    have h1 : (L (M.tan.symm q) : p.c.F 0) = scDeriv (E := G) (F := p.c.F) M.U t M.cen q + (a (M.tan.symm q) : p.c.F 0) := by
      rw [hL, linAt_apply, tan_symm_apply]
      have h2 := scDeriv_comp_apply' (G := p.c.F) M.relOpen p.c.relOpen M.smooth_gr.isSc1 (hfs.isSc1_principal_comp_r p.isChart) M.maps_U M.cen_lvl q
      rw [M.levelMap_gr] at h2
      rw [Dg, h2]
      congr 1
      exact congrArg (fun T : G 0 →L[ℝ] p.c.F 0 => T q) (scDeriv_eq_of_eqOn_relOpen M.relOpen (IsScSmooth.comp M.relOpen.isScDomain p.c.relOpen.isScDomain (ChartParam.isScSmooth_principal_r hfs) M.smooth_gr M.maps_U).isSc1 t1.isSc1 subset_rfl subset_rfl
        (fun u hu => by change p.c.principal _ (r p.c.R (M.gr u)) = _; rw [M.r_gr hu]) M.cen_lvl)
    have h3 := hsum q
    rw [M.scDeriv_apply_zero t1 t0] at h3
    change M.lin f (M.tan (M.tan.symm q) : G 0) - M.A _ (L (M.tan.symm q) : p.c.F 0) = -(K₁ (M.tan (M.tan.symm q) : G 0) + M.A _ (a (M.tan.symm q) : p.c.F 0))
    rw [M.tan.apply_symm_apply, h1, map_add, h3]
    change M.lin f q - (M.lin f q + K₁ q + _) = _
    abel
  rw [e]
  exact (((k1.comp_clm _).comp_clm _).add k2).neg

/-- **The reading in the parametrization**: `T : range Dr(c) → range ρ(c)` differs from the derivative of the section by a compact operator. -/
theorem reads (hf : B.IsScFredholmSection f) {T : FredholmOp (rangeS M.dr) (rangeS M.dq)} (h : IsCompactOperator ((rangeS M.dq).subtypeL ∘L T.1 - M.lin f ∘L (rangeS M.dr).subtypeL)) : Reads p hf M.tan M.fibre T := fun L hL => by
  refine near_of_isCompact ?_
  let π : F' 0 →L[ℝ] rangeS M.dq := M.dq.codRestrict (rangeS M.dq) fun v => ⟨v, rfl⟩
  have hπ : ∀ y : rangeS M.dq, π (y : F' 0) = y := fun y => Subtype.ext (M.dq_eq_of_mem y.2)
  have e : T.1 ∘L (M.tan : ↥p.T →L[ℝ] rangeS M.dr) - (M.fibre : ↥p.K →L[ℝ] rangeS M.dq) ∘L L =
      π ∘L (((rangeS M.dq).subtypeL ∘L T.1 - M.lin f ∘L (rangeS M.dr).subtypeL) ∘L (M.tan : ↥p.T →L[ℝ] rangeS M.dr) + ((M.lin f ∘L (rangeS M.dr).subtypeL) ∘L (M.tan : ↥p.T →L[ℝ] rangeS M.dr) - (rangeS M.dq).subtypeL ∘L (M.fibre : ↥p.K →L[ℝ] rangeS M.dq) ∘L L)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    change T.1 (M.tan v) - M.fibre (L v) = π (((T.1 (M.tan v) : F' 0) - M.lin f (M.tan v)) + (M.lin f (M.tan v) - (M.fibre (L v) : F' 0)))
    rw [sub_add_sub_cancel, map_sub, hπ, hπ]
  change IsCompactOperator (T.1 ∘L (M.tan : ↥p.T →L[ℝ] rangeS M.dr) - (M.fibre : ↥p.K →L[ℝ] rangeS M.dq) ∘L L)
  rw [e]
  exact ((h.comp_clm _).add (M.isCompact_sub hf.isScSmooth hL)).clm_comp π

/-- **The derivative of the section and the filled section.** Let `Ff` be sc-smooth on `U` with `Ff(r u) = A(r u) f̂(g(r u))`, and let `s` be an sc⁺-section. On `range Dr(c)` the derivative of `Ff - s` at a smooth centre `c` differs from the derivative of the section by a compact operator. -/
theorem isCompact_filled (hf : B.IsScSmoothSection f) {Ff s : G 0 → F' 0} (hF : IsScSmooth (E := G) (F := F') M.U Ff) (hs : IsScPlus (E := G) (F := F') M.U s) (hFs : ∀ u ∈ M.U, Ff (r M.R u) = M.sect f u) (hc : G.toBase 1 M.cen ∈ G.smooth) :
    IsCompactOperator (scDeriv (E := G) (F := F') M.U (fun u => Ff u - s u) M.cen ∘L (rangeS M.dr).subtypeL - M.lin f ∘L (rangeS M.dr).subtypeL) := by
  have hsm := hs.isScSmooth M.relOpen.isScDomain
  -- the derivative of the difference
  have h2 : ∀ v, scDeriv (E := G) (F := F') M.U (fun u => Ff u - s u) M.cen v = scDeriv (E := G) (F := F') M.U Ff M.cen v - scDeriv (E := G) (F := F') M.U s M.cen v := by
    have d1 := (hF.isSc1.isSc1With_scDeriv).hasFDerivWithinAt M.cen M.cen_lvl
    have d2 := (hsm.isSc1.isSc1With_scDeriv).hasFDerivWithinAt M.cen M.cen_lvl
    have d3 := ((hF.sub M.relOpen.isScDomain hsm).isSc1.isSc1With_scDeriv).hasFDerivWithinAt M.cen M.cen_lvl
    have h1 := (M.relOpen.isScDomain.uniqueDiffWithinAt 1 M.cen M.cen_lvl).eq d3 (d1.sub d2)
    exact fun v => congrFun ((G.denseRange_inclK 0 1).equalizer (scDeriv (E := G) (F := F') M.U (fun u => Ff u - s u) M.cen).continuous ((scDeriv (E := G) (F := F') M.U Ff M.cen).continuous.sub (scDeriv (E := G) (F := F') M.U s M.cen).continuous) (funext fun x => DFunLike.congr_fun h1 x)) v
  -- the filled section on the tangent space of the retract
  have h3 : ∀ v, M.lin f v = scDeriv (E := G) (F := F') M.U Ff M.cen (M.dr v) := fun v => by
    have h4 := scDeriv_comp_apply' (G := F') M.relOpen M.relOpen M.smooth_r.isSc1 hF.isSc1 M.maps_r M.cen_lvl v
    rw [M.levelMap_r] at h4
    refine Eq.trans ?_ h4.symm
    have h5 : IsSc1 (F := F') M.U (Ff ∘ r M.R) := (IsScSmooth.comp M.relOpen.isScDomain M.relOpen.isScDomain hF M.smooth_r M.maps_r).isSc1
    exact (congrArg (fun T : G 0 →L[ℝ] F' 0 => T v) (scDeriv_eq_of_eqOn_relOpen M.relOpen h5 (M.isScSmooth_sect hf).isSc1 subset_rfl subset_rfl hFs M.cen_lvl)).symm
  have hzl' : M.cen ∈ G.smoothLvl 1 := by
    obtain ⟨z', h1, h2⟩ := exists_smoothLvl_one_of_mem_smooth hc
    rwa [← G.toBase_injective 1 h1]
  have k := (hs.isCompactOperator_deriv M.relOpen.isScDomain M.cen_lvl hzl').1
  have e : scDeriv (E := G) (F := F') M.U (fun u => Ff u - s u) M.cen ∘L (rangeS M.dr).subtypeL - M.lin f ∘L (rangeS M.dr).subtypeL = -(scDeriv (E := G) (F := F') M.U s M.cen ∘L (rangeS M.dr).subtypeL) := by
    refine ContinuousLinearMap.ext fun v => ?_
    change scDeriv (E := G) (F := F') M.U (fun u => Ff u - s u) M.cen v - M.lin f v = -scDeriv (E := G) (F := F') M.U s M.cen v
    rw [h2, h3, M.dr_eq_of_mem v.2]; abel
  rw [e]
  exact (k.comp_clm _).neg

/-- The tangent space of the retract as the image of the projection of the data of the filler. -/
def domEq {L : G 0 →L[ℝ] F' 0} (d : FillData L) (hp : d.p = M.dr) : rangeS M.dr ≃L[ℝ] rangeS d.p := ContinuousLinearEquiv.ofEq _ _ (by rw [hp])

/-- The fibre as the image of the projection of the data of the filler. -/
def codEq {L : G 0 →L[ℝ] F' 0} (d : FillData L) (hq : d.q = M.dq) : rangeS M.dq ≃L[ℝ] rangeS d.q := ContinuousLinearEquiv.ofEq _ _ (by rw [hq])

theorem domEq_apply {L : G 0 →L[ℝ] F' 0} (d : FillData L) (hp : d.p = M.dr) (v : rangeS M.dr) : (M.domEq d hp v : G 0) = v := rfl
theorem codEq_apply {L : G 0 →L[ℝ] F' 0} (d : FillData L) (hq : d.q = M.dq) (v : rangeS M.dq) : (M.codEq d hq v : F' 0) = v := rfl

/-- **The reading by the filled section.** Let `Ff` be sc-smooth on `U` with `Ff(r u) = A(r u) f̂(g(r u))`, let `s` be an sc⁺-section, and let `d` be the data of the filler for `D(Ff - s)(c)` at a smooth centre `c`, with the projections `Dr(c)` and `ρ(c)`. Then the restriction `range Dr(c) → range ρ(c)` of `D(Ff - s)(c)` is a reading of `Lin (f, x)`. -/
theorem reads_resOp (hf : B.IsScFredholmSection f) {Ff s : G 0 → F' 0} (hF : IsScSmooth (E := G) (F := F') M.U Ff) (hs : IsScPlus (E := G) (F := F') M.U s) (hFs : ∀ u ∈ M.U, Ff (r M.R u) = M.sect f u) (hc : G.toBase 1 M.cen ∈ G.smooth)
    (hL : (scDeriv (E := G) (F := F') M.U (fun u => Ff u - s u) M.cen).IsFredholm) (d : FillData (scDeriv (E := G) (F := F') M.U (fun u => Ff u - s u) M.cen)) (hp : d.p = M.dr) (hq : d.q = M.dq) :
    Reads p hf (M.tan.trans (M.domEq d hp)) (M.fibre.trans (M.codEq d hq)) (d.resOp hL) := by
  let T : FredholmOp (rangeS M.dr) (rangeS M.dq) := conjOp (M.domEq d hp).symm (M.codEq d hq).symm (d.resOp hL)
  have h1 : Reads p hf M.tan M.fibre T := M.reads hf (M.isCompact_filled hf.isScSmooth hF hs hFs hc)
  have h2 : Orientation.Near (M.domEq d hp) (M.codEq d hq) T (d.resOp hL) := near_of_eq fun _ => rfl
  exact fun L hL => (h1 L hL).trans h2

end RetractParam

end SFT
