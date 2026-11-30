import GWMemoir.S2DegEtaMul
import GWMemoir.S2EtaOp

/-!
# The zeroth-order part at a small smooth `η` at a smooth centre, as a block multiplier

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a smooth point `η₀` of the ball, at a smooth centre `u` on `sphere3`, `J = jStd`.
With the point read in the chart at the centre `zᵢ` of disc `i` and the value in the chart at
`u(zᵢ)`, `Y(p) = (a(p), χ(p) c̃₀(place p))` and `R_{d'l}(p) = ε⁻¹ ∂_{d'} c_{i,l}(η₀)(p)`, the
coefficient of `rec_{i,l}` in the block `(i, d, k)` of `D f_u(η₀) − D_Z ∘ C` is

  `β · (∂_{c_l} P_{kd}(Y) + ∑_{d', l'} ∂_{c_l} Q_{kdd'l'}(Y) R_{d'l'} − e_k*(W_l(place p) e_d))`,
  `W_l(x) = Q(x, 0)(w ↦ DC̃(x) w b_l) + R̃_u(x)(·)(C̃(x) b_l)`  (`s2EtaW`).

The chart readings are smooth on the open set `s2EtaU i` of the strip, which contains the closed
disc for a small `η₀` (`GWMemoir.S2DegLin.S2EtaSmall`); the cut-off `β` vanishes off the closed
disc, so these coefficients are smooth with support in `KP`.

* `s2MulL n`: a block multiplier with smooth coefficients supported in `KP`, from the section
  blocks of level `n` to the fibre blocks of level `n + 1`; `coeFn_s2MulB`, `toBase_s2MulL`;
* `s2EtaCoef`, **`contDiff_s2EtaCoef`**, `tsupport_s2EtaCoef`.

At `u = id` this is `GWMemoir.S2EtaOp`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin


/-! ## 1. Block multipliers -/

section Mul

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {c : Fin A.nd → Fin 2 → Fin (Module.finrank ℝ E2) → Fin (Module.finrank ℝ E2) → ℝ × ℝ → ℝ}
  (hc : ∀ i d k l, ContDiff ℝ ∞ (c i d k l)) (hcK : ∀ i d k l, tsupport (c i d k l) ⊆ idCC.K)

/-- The block `(i, d, k)` of the multiplier on level `n`: `∑_l c i d k l · rec_{i,l}`. -/
def s2MulBlk (n : ℕ) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ∑ l, ((inclH (Neck.δ_nonneg δ h0 hmono (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))
      (by omega : 2 + (n + 1) ≤ 3 + n) le_rfl).comp
    (idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hc o.1 o.2.1 o.2.2 l)
      (hcK o.1 o.2.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono (n + 1)))).comp
        ((secProjL δ h0 hmono n (o.1, l)).comp
          (recOp sphere3_chartsOnto hu hA G δ h0 hmono n))

/-- **The multiplier on level `n`**, into the fibre blocks of level `n + 1`. -/
def s2MulL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1) :=
  (ContinuousLinearMap.pi fun o => s2MulBlk hu hA G δ h0 hmono hc hcK n o).prod 0

lemma val_s2MulL (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    H.val ((s2MulL hu hA G δ h0 hmono hc hcK n v).1 o) =
      ∑ l, idCC.compMul (c o.1 o.2.1 o.2.2 l)
        (H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono n v).1 (o.1, l))) := by
  change H.val (s2MulBlk hu hA G δ h0 hmono hc hcK n o v) = _
  rw [s2MulBlk, _root_.sum_apply]
  refine (map_sum (valCLM (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact ChartChange.val_op (hc o.1 o.2.1 o.2.2 l) (hcK o.1 o.2.1 o.2.2 l)
    (Neck.δ_nonneg δ h0 hmono (n + 1)) _

/-- The multiplier on level `0`, read in the fibre blocks of level `0`. -/
def s2MulB : (blocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  ((fibreBlocks A δ h0 hmono).incl 0).comp (s2MulL hu hA G δ h0 hmono hc hcK 0)

lemma val_s2MulB (v : (blocks A δ h0 hmono) 0) (o : Ix A) :
    H.val ((s2MulB hu hA G δ h0 hmono hc hcK v).1 o) =
      ∑ l, idCC.compMul (c o.1 o.2.1 o.2.2 l)
        (H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono 0 v).1 (o.1, l))) := by
  change H.val (((fibreBlocks A δ h0 hmono).toBase 1 (s2MulL hu hA G δ h0 hmono hc hcK 0 v)).1 o) =
    _
  rw [val_fibre_toBase, val_s2MulL]

lemma coeFn_s2MulB (v : (blocks A δ h0 hmono) 0) (o : Ix A) :
    (H.val ((s2MulB hu hA G δ h0 hmono hc hcK v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ l, c o.1 o.2.1 o.2.2 l x *
        H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono 0 v).1 (o.1, l)) x := by
  rw [val_s2MulB]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun l => idCC.compMul
      (c o.1 o.2.1 o.2.2 l)
        (H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono 0 v).1 (o.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul (hc o.1 o.2.1 o.2.2 l).continuous
      (hcK o.1 o.2.1 o.2.2 l)
      (H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono 0 v).1 (o.1, l)))]
    with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

/-- **The multiplier on level `n` agrees with level `0` along the inclusions.** -/
lemma toBase_s2MulL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (s2MulL hu hA G δ h0 hmono hc hcK n v) =
      s2MulB hu hA G δ h0 hmono hc hcK ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase (n + 1) _ o).trans ?_).trans
    (val_s2MulB hu hA G δ h0 hmono hc hcK _ o).symm
  rw [val_s2MulL]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← toBase_recOp sphere3_chartsOnto hu hA G δ h0 hmono hnn n v,
    val_blocks_toBase]

end Mul

/-! ## 2. The coefficients at `η₀` -/

section Coef

variable {u : sphere3.S → S2} (A : SectionAtlas (E := E2) sphere3 u)
  (Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2) (η₀ : Section E2 sphere3)

/-- The point `(a(p), χ(p) c̃₀(place p))` at which the coefficients are evaluated. -/
def s2EtaY (i : Fin A.nd) (p : ℝ × ℝ) : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
  Sum.elim (fun m => s2aPt m p) fun l =>
    chiP p * crd l (s2C u (A.center i) η₀ (sphere3.place (A.center i) (A.ε i) p))

/-- `ε⁻¹ ∂_{d'} c_{i,l}(η₀)`. -/
def s2EtaR (i : Fin A.nd) (t : Fin 2 × Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  (A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η₀) p (dir2 t.1)

variable (u) in
/-- `W_l(x) e = Q(x, 0)(w ↦ DC̃(x) w b_l) e + R̃_u(x)(e)(C̃(x) b_l)`. -/
def s2EtaW (z : S2) (l : Fin (Module.finrank ℝ E2)) (x e : E2) : E2 :=
  s2Qm jStd u z (x, 0) ((ContinuousLinearMap.apply ℝ E2 (Module.finBasis ℝ E2 l)).comp
      (fderiv ℝ (s2CT jStd u z η₀) x)) e +
    s2RCL Z₀ u z x e (s2CT jStd u z η₀ x (Module.finBasis ℝ E2 l))

variable {A} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hA : DiscsInCharts A)

variable (A) in
/-- **The coefficient** of `rec_{i,l}` in the block `(i, d, k)`. -/
def s2EtaCoef (i : Fin A.nd) (d : Fin 2) (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  discCut p * (NcAny.pG (s2gP jStd u (A.center i) (A.ε i) (s2BlkEps jStd hu hA) k d)
      (Sum.inr l) (s2EtaY A η₀ i p) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
      NcAny.pG (s2gQ jStd u (A.center i) (A.ε i) (s2BlkEps jStd hu hA) k d t.1 t.2)
        (Sum.inr l) (s2EtaY A η₀ i p) * s2EtaR A η₀ i t p -
    crd k (s2EtaW u Z₀ η₀ (A.center i) l (sphere3.place (A.center i) (A.ε i) p)
      (EuclideanSpace.single d 1)))

variable {Z₀ η₀} (hZ : IsDiscSmooth Z₀)

lemma tsupport_s2EtaCoef (i : Fin A.nd) (d : Fin 2) (k l : Fin (Module.finrank ℝ E2)) :
    tsupport (s2EtaCoef A Z₀ η₀ hu hA i d k l) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_discCut_KP

variable (η₀) in
/-- The open set of the strip where `U` is defined and `C̃` is smooth. -/
def s2EtaU (i : Fin A.nd) : Set (ℝ × ℝ) :=
  sphere3.place (A.center i) (A.ε i) ⁻¹' s2UDom u (A.center i) ∩
    (fun p => (sphere3.place (A.center i) (A.ε i) p,
      s2C u (A.center i) η₀ (sphere3.place (A.center i) (A.ε i) p))) ⁻¹'
        s2Good jStd u (A.center i)

variable (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η₀) (s2UDom u z))

include hu in
lemma isOpen_placeU (i : Fin A.nd) :
    IsOpen (sphere3.place (A.center i) (A.ε i) ⁻¹' s2UDom u (A.center i)) :=
  (isOpen_s2UDom hu.continuous _).preimage (contDiff_place (X := sphere3) _ _).continuous

include hu hη in
lemma contDiffAt_s2C_place (i : Fin A.nd) {p : ℝ × ℝ}
    (hp : p ∈ sphere3.place (A.center i) (A.ε i) ⁻¹' s2UDom u (A.center i)) :
    ContDiffAt ℝ ∞ (fun p => s2C u (A.center i) η₀ (sphere3.place (A.center i) (A.ε i) p)) p :=
  ((hη (A.center i)).contDiffAt ((isOpen_s2UDom hu.continuous _).mem_nhds hp)).comp p
    (contDiff_place (X := sphere3) _ _).contDiffAt

include hu hη in
lemma isOpen_s2EtaU (i : Fin A.nd) : IsOpen (s2EtaU η₀ i) :=
  ContinuousOn.isOpen_inter_preimage
    (fun _ hp => ((contDiff_place (X := sphere3) _ _).continuous.continuousAt.prodMk
      (contDiffAt_s2C_place hu hη i hp).continuousAt).continuousWithinAt)
    (isOpen_placeU hu i) (isOpen_s2Good hu)

include hu hη in
lemma contDiffAt_cU_eta (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ}
    (hp : p ∈ sphere3.place (A.center i) (A.ε i) ⁻¹' s2UDom u (A.center i)) :
    ContDiffAt ℝ ∞ (cU A i l η₀) p :=
  (crdL l).contDiff.contDiffAt.comp p (contDiffAt_s2C_place hu hη i hp)

include hu hη in
lemma contDiffAt_s2EtaY (i : Fin A.nd) {p : ℝ × ℝ}
    (hp : p ∈ sphere3.place (A.center i) (A.ε i) ⁻¹' s2UDom u (A.center i)) :
    ContDiffAt ℝ ∞ (s2EtaY A η₀ i) p := by
  refine contDiffAt_pi.2 fun m => ?_
  cases m with
  | inl m => exact (contDiff_s2aPt m).contDiffAt
  | inr l => exact contDiff_chiP.contDiffAt.mul (contDiffAt_cU_eta hu hη i l hp)

include hu hη in
lemma contDiffAt_s2EtaR (i : Fin A.nd) (t : Fin 2 × Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ}
    (hp : p ∈ sphere3.place (A.center i) (A.ε i) ⁻¹' s2UDom u (A.center i)) :
    ContDiffAt ℝ ∞ (s2EtaR A η₀ i t) p := by
  have hO := isOpen_placeU hu i
  have h1 : ContDiffOn ℝ ∞ (cU A i t.2 η₀)
      (sphere3.place (A.center i) (A.ε i) ⁻¹' s2UDom u (A.center i)) :=
    fun p' hp' => (contDiffAt_cU_eta hu hη i t.2 hp').contDiffWithinAt
  have h2 := (h1.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt (hO.mem_nhds hp)
  exact contDiffAt_const.mul (h2.clm_apply contDiffAt_const)

include hu hZ in
lemma contDiffOn_crd_s2RCL (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (e w : E2) :
    ContDiffOn ℝ ∞ (fun p =>
      crd k (s2RCL Z₀ u (A.center i) (sphere3.place (A.center i) (A.ε i) p) w e))
      (sphere3.place (A.center i) (A.ε i) ⁻¹' s2UDom u (A.center i)) :=
  (((crdL k).contDiff.comp_contDiffOn (contDiffOn_s2ZU_place hu (A.center i) (A.ε i) e w)).add
    ((crdL k).contDiff.comp_contDiffOn
      (contDiffOn_s2Z₀_place hZ hu (A.center i) (A.ε_pos i) _ _))).congr fun p _ => by
    erw [s2RCL_apply, map_add]; rfl

set_option maxRecDepth 10000 in
include hu hη hZ in
lemma contDiffAt_s2EtaW (i : Fin A.nd) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ} (hp : p ∈ s2EtaU η₀ i) :
    ContDiffAt ℝ ∞ (fun p => crd k (s2EtaW u Z₀ η₀ (A.center i) l
      (sphere3.place (A.center i) (A.ε i) p) (EuclideanSpace.single d 1))) p := by
  set z := A.center i
  set pl := sphere3.place (A.center i) (A.ε i)
  have hpl : ContDiff ℝ ∞ pl := contDiff_place (X := sphere3) _ _
  have hO := isOpen_placeU hu i
  have hp1 : p ∈ pl ⁻¹' s2UDom u z := hp.1
  have hCT : ContDiffAt ℝ ∞ (s2CT jStd u z η₀) (pl p) := s2_contDiffAt_CT hu hη jStd z hp.2
  have hdCT : ContDiffAt ℝ ∞ (fderiv ℝ (s2CT jStd u z η₀)) (pl p) :=
    hCT.fderiv_right (m := ∞) (by simp)
  have hJ := contDiff_s2J jStd z
  have hJ' := contDiff_s2J jStd (u z)
  have hU : ContDiffAt ℝ ∞ (fun p => s2U u z (pl p)) p :=
    ((contDiffOn_s2U hu z).contDiffAt ((isOpen_s2UDom hu.continuous z).mem_nhds hp1)).comp p
      hpl.contDiffAt
  -- the `Q` part
  have hL : ContDiffAt ℝ ∞ (fun p => (ContinuousLinearMap.apply ℝ E2
      (Module.finBasis ℝ E2 l)).comp (fderiv ℝ (s2CT jStd u z η₀) (pl p))) p :=
    contDiffAt_const.clm_comp (hdCT.comp p hpl.contDiffAt)
  set Lf : ℝ × ℝ → E2 →L[ℝ] E2 := fun p => (ContinuousLinearMap.apply ℝ E2
    (Module.finBasis ℝ E2 l)).comp (fderiv ℝ (s2CT jStd u z η₀) (pl p)) with hLf
  have hQ : ContDiffAt ℝ ∞ (fun p => s2Qm jStd u z (pl p, 0) (Lf p)
      (EuclideanSpace.single d 1)) p := by
    have e : (fun p => s2Qm jStd u z (pl p, 0) (Lf p) (EuclideanSpace.single d 1)) = fun p =>
        ((1 / 2 : ℝ) • (Lf p + s2J jStd (u z) (s2U u z (pl p)) ∘L Lf p ∘L s2J jStd z (pl p)))
          (EuclideanSpace.single d 1) :=
      funext fun p => by erw [s2Qm_zero]
    rw [e]
    have hJp : ContDiffAt ℝ ∞ (fun p => s2J jStd z (pl p)) p := (hJ.comp hpl).contDiffAt
    have hJp' : ContDiffAt ℝ ∞ (fun p => s2J jStd (u z) (s2U u z (pl p))) p :=
      hJ'.contDiffAt.comp p hU
    exact ((hL.add (hJp'.clm_comp (hL.clm_comp hJp))).const_smul (1 / 2 : ℝ)).clm_apply
      contDiffAt_const
  -- the `R̃` part
  have hR : ContDiffAt ℝ ∞ (fun p => crd k (s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1)
      (s2CT jStd u z η₀ (pl p) (Module.finBasis ℝ E2 l)))) p := by
    have e : (fun p => crd k (s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1)
        (s2CT jStd u z η₀ (pl p) (Module.finBasis ℝ E2 l)))) = fun p =>
        ∑ m, crd m (s2CT jStd u z η₀ (pl p) (Module.finBasis ℝ E2 l)) *
          crd k (s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1) (Module.finBasis ℝ E2 m)) :=
      funext fun p => by
        conv_lhs => rw [← crd_basis_sum (s2CT jStd u z η₀ (pl p) (Module.finBasis ℝ E2 l))]
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun m _ => by
          rw [map_smul, map_smul, smul_eq_mul]
    rw [e]
    refine ContDiffAt.sum fun m _ => ?_
    have h1 : ContDiffAt ℝ ∞ (fun p => crd m (s2CT jStd u z η₀ (pl p)
        (Module.finBasis ℝ E2 l))) p :=
      (crdL m).contDiff.contDiffAt.comp p
        (((hCT.comp p hpl.contDiffAt)).clm_apply contDiffAt_const)
    have h2 : ContDiffAt ℝ ∞ (fun p => crd k (s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1)
        (Module.finBasis ℝ E2 m))) p :=
      (contDiffOn_crd_s2RCL hu hZ i k (Module.finBasis ℝ E2 m)
        (EuclideanSpace.single d 1)).contDiffAt (hO.mem_nhds hp1)
    exact h1.mul h2
  have e : (fun p => crd k (s2EtaW u Z₀ η₀ z l (pl p) (EuclideanSpace.single d 1))) = fun p =>
      crdL k (s2Qm jStd u z (pl p, 0) (Lf p) (EuclideanSpace.single d 1)) +
      crd k (s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1)
        (s2CT jStd u z η₀ (pl p) (Module.finBasis ℝ E2 l))) :=
    funext fun p => by unfold s2EtaW; exact map_add (crd k) _ _
  rw [e]
  exact ((crdL k).contDiff.contDiffAt.comp p hQ).add hR

variable (hs : S2EtaSmall jStd hu hA η₀)

omit hZ hη in
lemma closedDisc_sub_s2EtaU (hs' : S2EtaSmall jStd hu hA η₀) (i : Fin A.nd) :
    closedDisc ⊆ s2EtaU η₀ i := by
  intro p hp
  obtain ⟨h1, -⟩ := hs' i p (closedDisc_sub_KP hp)
  exact ⟨h1.1.1, h1.1, h1.2.1⟩

include hη hs hZ in
/-- **The coefficients are smooth.** -/
theorem contDiff_s2EtaCoef (i : Fin A.nd) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (s2EtaCoef A Z₀ η₀ hu hA i d k l) := by
  have hG := contDiff_s2gP jStd u (A.center i) (A.ε i) _ hu (s2BlkEps_pos jStd hu hA)
    (s2BlkEps_spec jStd hu hA i) k d
  have hGQ := fun t : Fin 2 × Fin (Module.finrank ℝ E2) => contDiff_s2gQ jStd u (A.center i)
    (A.ε i) _ hu (s2BlkEps_pos jStd hu hA) (s2BlkEps_spec jStd hu hA i) k d t.1 t.2
  have hf : ContDiffOn ℝ ∞ (fun p =>
      NcAny.pG (s2gP jStd u (A.center i) (A.ε i) (s2BlkEps jStd hu hA) k d) (Sum.inr l)
        (s2EtaY A η₀ i p) +
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        NcAny.pG (s2gQ jStd u (A.center i) (A.ε i) (s2BlkEps jStd hu hA) k d t.1 t.2)
          (Sum.inr l) (s2EtaY A η₀ i p) * s2EtaR A η₀ i t p -
      crd k (s2EtaW u Z₀ η₀ (A.center i) l (sphere3.place (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1))) (s2EtaU η₀ i) := fun p hp =>
    ((((NcAny.contDiff_pG hG _).contDiffAt.comp p (contDiffAt_s2EtaY hu hη i hp.1)).add
      (ContDiffAt.sum fun t _ =>
        ((NcAny.contDiff_pG (hGQ t) _).contDiffAt.comp p
          (contDiffAt_s2EtaY hu hη i hp.1)).mul (contDiffAt_s2EtaR hu hη i t hp.1))).sub
      (contDiffAt_s2EtaW hu hZ hη i d k l hp)).contDiffWithinAt
  exact s2_contDiff_mul_of_closed contDiff_discCut (fun p hp => discCut_eq_zero hp)
    isCompact_closedDisc.isClosed (isOpen_s2EtaU hu hη i) (closedDisc_sub_s2EtaU hu hA hs i) hf

end Coef

end S2DegLin

end GWMemoir
