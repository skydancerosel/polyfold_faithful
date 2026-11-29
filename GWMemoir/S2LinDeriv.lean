import GWMemoir.S2LinCoef
import GWMemoir.S2BlkSc

/-!
# The linearization of the section at `u = id`, at `η = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at the point `η = 0` of `f_u` (`GWMemoir.s2F`, (4.2), p. 102) on `sphere3`, `u = id`:

* **`hasFDerivAt_s2F_zero`**: `s2F` has the derivative `s2DF` at `0`; `s2DF v` is the derivative
  `s2DL 0 v` of the block map (`GWMemoir.S2LinBlk`), with no projection: `s2DL 0 v` lies in the
  fibre and the projection `Φ` fixes it (`s2Phi_s2DL`, `s2DL_mem_fibreSpace`);
* **`scDeriv_s2F_zero`**, **`derivOpAt_s2F_zero`**: the sc-derivative and the linearization
  operator of Proposition 4.23 at `0` have level-`0` map `s2DF`;
* **`coeFn_s2DF_disc`**: pointwise on the closed disc of each block, `D f_u(0) h` is
  `β ∑_l ∂_{c_l} P_{kd}(a, 0) rec_l h + ∑_{d', l} e_k*(½ (B + J̃ B j̃) e_d) ru_{d'l} h`,
  `B = s2Bm d' l`, with the coefficients of `GWMemoir.S2LinCoef`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- A map into a normed space is differentiable with derivative `D` when its composite with a
linear isometric embedding is, with derivative `ι ∘ D`. -/
theorem hasFDerivAt_of_isometry_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ι : F →ₗᵢ[ℝ] G) {f : E → F} {D : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt (fun y => ι (f y)) (ι.toContinuousLinearMap.comp D) x) :
    HasFDerivAt f D x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  rw [← Asymptotics.isLittleO_norm_left] at h ⊢
  refine h.congr_left fun v => ?_
  change ‖ι (f (x + v)) - ι (f x) - ι (D v)‖ = ‖f (x + v) - f x - D v‖
  rw [← map_sub, ← map_sub, ι.norm_map]

variable (J : AlmostComplexStructure E2 S2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The inclusion of the section space into the blocks, on level `0`. -/
def s2SecIn : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
  ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL

lemma hasFDerivAt_s2BlkL_sec :
    HasFDerivAt (fun x : (s2SecSc hA δ h0 hmono) 0 => s2BlkL J hA G δ h0 hmono 0 x.1)
      ((s2DL J hA G δ h0 hmono 0).comp (s2SecIn hA δ h0 hmono)) 0 := by
  have h1 := hasFDerivAt_s2BlkL_zero J hA G δ h0 hmono 0
  rw [← map_zero (s2SecIn hA δ h0 hmono)] at h1
  exact h1.comp 0 (s2SecIn hA δ h0 hmono).hasFDerivAt

/-- Near `0`, `s2F` is the block map: its derivative there is `s2DL 0`. -/
lemma hasFDerivAt_s2F_val :
    HasFDerivAt (fun x => (s2F J hA G δ h0 hmono x).1)
      ((s2DL J hA G δ h0 hmono 0).comp (s2SecIn hA δ h0 hmono)) 0 := by
  refine (hasFDerivAt_s2BlkL_sec J hA G δ h0 hmono).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (s2Rad_pos J A))] with x hx
  exact s2F_eq_ball J hA G δ h0 hmono hx

/-- **The projection `Φ` fixes the derivative of the block map** on the section space. -/
theorem s2Phi_s2DL (v : (s2SecSc hA δ h0 hmono) 0) :
    s2Phi J hA δ h0 hmono 0 (s2DL J hA G δ h0 hmono 0 v.1) = s2DL J hA G δ h0 hmono 0 v.1 := by
  have h1 : HasFDerivAt (fun x => (s2F J hA G δ h0 hmono x).1)
      ((s2Phi J hA δ h0 hmono 0).comp
        ((s2DL J hA G δ h0 hmono 0).comp (s2SecIn hA δ h0 hmono))) 0 :=
    (s2Phi J hA δ h0 hmono 0).hasFDerivAt.comp 0 (hasFDerivAt_s2BlkL_sec J hA G δ h0 hmono)
  have h2 := congrArg (fun T => T v) (h1.unique (hasFDerivAt_s2F_val J hA G δ h0 hmono))
  exact h2

/-- **The derivative of the block map at `0` takes values in the fibre.** -/
theorem s2DL_mem_fibreSpace (v : (s2SecSc hA δ h0 hmono) 0) :
    s2DL J hA G δ h0 hmono 0 v.1 ∈ fibreSpace J A δ h0 hmono := by
  rw [← s2Phi_s2DL J hA G δ h0 hmono v]
  exact s2Phi_mem J hA δ h0 hmono _

lemma s2DL_mem_level (v : (s2SecSc hA δ h0 hmono) 0) :
    s2DL J hA G δ h0 hmono 0 v.1 ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0 := by
  rw [← s2Phi_s2DL J hA G δ h0 hmono v, ScBanach.mem_levelSub, toBase_s2Phi]
  exact s2Phi_mem J hA δ h0 hmono _

/-- **The linearization `D f_u(0)`** on level `0`: the derivative of the block map at `0`,
restricted to the section space. -/
def s2DF : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2FibSc J hA δ h0 hmono) 0 :=
  ((s2DL J hA G δ h0 hmono 0).comp (s2SecIn hA δ h0 hmono)).codRestrict _
    (s2DL_mem_level J hA G δ h0 hmono)

lemma val_s2DF (v : (s2SecSc hA δ h0 hmono) 0) :
    (s2DF J hA G δ h0 hmono v).1 = s2DL J hA G δ h0 hmono 0 v.1 := rfl

/-- **`f_u` has the derivative `s2DF` at `0`.** -/
theorem hasFDerivAt_s2F_zero :
    HasFDerivAt (s2F J hA G δ h0 hmono) (s2DF J hA G δ h0 hmono) 0 := by
  refine hasFDerivAt_of_isometry_comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0).subtypeₗᵢ ?_
  exact (hasFDerivAt_s2F_val J hA G δ h0 hmono).congr_fderiv
    (ContinuousLinearMap.ext fun _ => rfl)

lemma s2_relOpen_univ :
    IsRelOpenInQuadrant (s2SecSc hA δ h0 hmono) univ univ :=
  ⟨isPartialQuadrant_univ _, univ, isOpen_univ, (inter_univ _).symm⟩

/-- **The sc-derivative of `f_u` at `0` is `s2DF`.** -/
theorem scDeriv_s2F_zero :
    scDeriv univ (s2F J hA G δ h0 hmono) 0 = s2DF J hA G δ h0 hmono :=
  scDeriv_zero_eq_of_hasFDerivAt (s2_relOpen_univ hA δ h0 hmono)
    (isScSmooth_s2F J hA G δ h0 hmono).isSc1 (mem_univ _) (hasFDerivAt_s2F_zero J hA G δ h0 hmono)

lemma s2_zero_mem_lvlSet :
    (0 : (s2SecSc hA δ h0 hmono) 1) ∈ (s2SecSc hA δ h0 hmono).lvlSet univ 1 := by
  rw [ScBanach.mem_lvlSet]; exact mem_univ _

/-- **The linearization operator of Proposition 4.23 at `η = 0`** has level-`0` map `s2DF`. -/
theorem derivOpAt_s2F_zero :
    derivOpAt (isScSmooth_s2F J hA G δ h0 hmono) (s2_zero_mem_lvlSet hA δ h0 hmono)
      (s2SecSc hA δ h0 hmono).zero_mem_smoothLvl_one 0 = s2DF J hA G δ h0 hmono := by
  rw [derivOpAt_zero, scDeriv_s2F_zero]

/-- **`D f_u(0)` pointwise on the closed disc of each block**: for `h` in the section space and
the block `o = (i, d, k)`, at almost every `x` of the closed disc,
`β ∑_l ∂_{c_l} P_{kd}(a, 0) rec_l h + ∑_{d', l} e_k*(½ (B + J̃ B j̃) e_d) ru_{d'l} h`,
`B = s2Bm d' l`, `J̃`, `j̃` the structures read in the chart at the centre of disc `i`. -/
theorem coeFn_s2DF_disc (v : (s2SecSc hA δ h0 hmono) 0) (o : Ix A) :
    ∀ᵐ x ∂cyl, x ∈ closedDisc →
      H.val ((s2DF J hA G δ h0 hmono v).1.1 o) x =
        discCut x * ∑ l, NcAny.pG
            (s2gP J (A.center o.1) (A.ε o.1) (s2BlkEps J A) o.2.2 o.2.1) (Sum.inr l) (s2y0 x) *
            H.val (s2recT hA G δ h0 hmono 0 v.1 o.1 l) x +
          ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
            crd o.2.2 (((1 / 2 : ℝ) • (s2Bm t.1 t.2 +
              s2J J (A.center o.1) (sphere3.place (A.center o.1) (A.ε o.1) x) ∘L s2Bm t.1 t.2 ∘L
                s2J jStd (A.center o.1) (sphere3.place (A.center o.1) (A.ε o.1) x)))
              (EuclideanSpace.single o.2.1 1)) *
            H.val (s2ruL hA G δ h0 hmono 0 (o.1, t.1, t.2) v.1) x := by
  filter_upwards [coeFn_s2DBlk J hA G δ h0 hmono 0 v.1 o] with x hx hxd
  change H.val (s2DBlk J hA G δ h0 hmono 0 o v.1) x = _
  rw [hx]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have e := s2gQ_y0 J (A.center o.1) (A.ε o.1) (s2BlkEps J A) (s2BlkEps_pos J A) hxd
    o.2.2 o.2.1 t.1 t.2
  exact congrArg (· * _) e

end GWMemoir
