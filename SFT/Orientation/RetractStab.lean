import SFT.Orientation.RetractRead
import SFT.Orientation.PathRead
import SFT.Orientation.StrongConj

/-!
# A stabilization in the parametrization by a retract

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7, 6.2.1, 6.6.2 and Lemma 6.6.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

Let `x` be a smooth point, `S` an sc⁺-section with `(f + S)(x) = 0` and `T` the linearization of `f + S` at `x`. Let `M` be a parametrization by a retract, `F̂` the filled section and `s` an sc⁺-section in the parameters, which corresponds to `-S` on the retract. Then `T` corresponds to the restriction of `L = D(F̂ - s)(c)` to
the tangent space of the retract, and not only up to a compact operator. A stabilization `(φ, π)` of `T` gives the stabilization `(A φ, π Dg)` of `L`.

* **`RetractParam.fibre_stabT`**: `A(c) T Dg = L Dr(c)`.
* `RetractParam.resOp_stabT`: `T` and the restriction of `L` correspond to each other.
* `RetractParam.totStab`, **`RetractParam.totStab_good`**, **`RetractParam.read_totStab`**: the stabilization of `L`, and its reading.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open Polyfold Polyfold.StrongRetr Polyfold.ChartPoint

noncomputable section

namespace SFT

open Orientation

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {f : X → Y} {x : X}

namespace RetractParam

variable {p : ChartPoint B x} {G F' : ScBanach} {C : Set (G 0)} (M : RetractParam p G F' C)

/-- **`A(c) T Dg = D(F̂ - s)(c) Dr(c)`** if `A(r u) Ŝ(g(r u)) = -s(r u)` for `u` near the centre. -/
theorem fibre_stabT (hf : B.IsScFredholmSection f) {S : X → Y} (hS : B.IsScPlusSection S) (hz : IsZeroAt P (sectionAdd P f S) x) {Ff s : G 0 → F' 0} (hF : IsScSmooth (E := G) (F := F') M.U Ff) (hs : IsScPlus (E := G) (F := F') M.U s)
    (hFs : ∀ u ∈ M.U, Ff (r M.R u) = M.sect f u) {V : Set (G 0)} (hV : IsOpen V) (hcV : G.toBase 1 M.cen ∈ V) (hSs : ∀ u ∈ M.U ∩ V, M.A (r M.R u) (p.c.principal S (M.gr u)) = -s (r M.R u)) (q : G 0) :
    M.A (G.toBase 1 M.cen) (p.stabT hf hS hz ⟨M.Dg q, M.Dg_mem q⟩ : p.c.F 0) = scDeriv (E := G) (F := F') M.U (fun u => Ff u - s u) M.cen (M.dr q) := by
  have hfs := hf.isScSmooth.sectionAdd hS
  set t : G 0 → p.c.F 0 := fun u => p.c.principal (sectionAdd P f S) (M.gr u) with ht
  have t1 : IsScSmooth (E := G) (F := p.c.F) M.U t := M.isScSmooth_principal hfs
  have t0 : t (G.toBase 1 M.cen) = 0 := by rw [ht]; change p.c.principal _ (M.gr _) = 0; rw [M.gr_cen]; exact (p.c.isZeroAt_iff hfs.1 p.mem_source).1 hz
  have h1 : (p.stabT hf hS hz ⟨M.Dg q, M.Dg_mem q⟩ : p.c.F 0) = scDeriv (E := G) (F := p.c.F) M.U t M.cen q := by
    rw [coe_stabT, linAt_apply]
    have h2 := scDeriv_comp_apply' (G := p.c.F) M.relOpen p.c.relOpen M.smooth_gr.isSc1 (hfs.isSc1_principal_comp_r p.isChart) M.maps_U M.cen_lvl q
    rw [M.levelMap_gr] at h2
    refine h2.trans ?_
    exact congrArg (fun T : G 0 →L[ℝ] p.c.F 0 => T q) (scDeriv_eq_of_eqOn_relOpen M.relOpen (IsScSmooth.comp M.relOpen.isScDomain p.c.relOpen.isScDomain (ChartParam.isScSmooth_principal_r hfs) M.smooth_gr M.maps_U).isSc1 t1.isSc1 subset_rfl subset_rfl
      (fun u hu => by change p.c.principal _ (r p.c.R (M.gr u)) = _; rw [M.r_gr hu]) M.cen_lvl)
  rw [h1, ← M.scDeriv_apply_zero t1 t0]
  have hd := hF.sub M.relOpen.isScDomain (hs.isScSmooth M.relOpen.isScDomain)
  have h4 := scDeriv_comp_apply' (G := F') M.relOpen M.relOpen M.smooth_r.isSc1 hd.isSc1 M.maps_r M.cen_lvl q
  rw [M.levelMap_r] at h4
  refine Eq.trans ?_ h4.symm
  have h5 : IsSc1 (F := F') M.U ((fun u => Ff u - s u) ∘ r M.R) := (IsScSmooth.comp M.relOpen.isScDomain M.relOpen.isScDomain hd M.smooth_r M.maps_r).isSc1
  have hVU : IsRelOpenInQuadrant G C (M.U ∩ V) := M.relOpen.inter_isOpen hV
  exact congrArg (fun T : G 0 →L[ℝ] F' 0 => T q) (scDeriv_eq_of_eqOn_relOpen hVU (M.isScSmooth_apply t1).isSc1 h5 inter_subset_left inter_subset_left (fun u hu => by
    change M.A (r M.R u) (p.c.principal (sectionAdd P f S) (M.gr u)) = Ff (r M.R u) - s (r M.R u)
    rw [p.c.principal_sectionAdd hf.isScSmooth.1 hS.1 (M.maps_gr hu.1), map_add, hSs u hu, hFs u hu.1, ← sub_eq_add_neg]; rfl) (z := M.cen) ⟨M.cen_memU, hcV⟩)

section Tot

variable (hf : B.IsScFredholmSection f) {L : G 0 →L[ℝ] F' 0} (hL : L.IsFredholm) (d : FillData L) (hp : d.p = M.dr) (hq : d.q = M.dq)

/-- `T` corresponds to the restriction of `L`. -/
theorem resOp_stabT {T : ↥p.T →L[ℝ] ↥p.K} (h : ∀ q, M.A (G.toBase 1 M.cen) (T ⟨M.Dg q, M.Dg_mem q⟩ : p.c.F 0) = L (M.dr q)) (v : ↥p.T) :
    (d.resOp hL).1 ((M.tan.trans (M.domEq d hp)) v) = (M.fibre.trans (M.codEq d hq)) (T v) := by
  obtain ⟨⟨_, q, rfl⟩, rfl⟩ := M.tan.symm.surjective v
  refine Subtype.ext ?_
  change L (M.tan (M.tan.symm ⟨M.dr q, _⟩) : G 0) = M.A (G.toBase 1 M.cen) (T (M.tan.symm ⟨M.dr q, _⟩) : p.c.F 0)
  rw [M.tan.apply_symm_apply]
  have h1 := h (M.dr q)
  rw [M.dr_idem] at h1
  exact h1.symm

variable {k : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (φ : (Fin k → ℝ) →L[ℝ] ↥p.K) (π : p.c.φ.model.E 0 →L[ℝ] K)

/-- **The stabilization `(A φ, π Dg)`** of `L`. -/
def totStab : Stab (G 0) (F' 0) (Fin k → ℝ) K := ⟨((rangeS M.dq).subtypeL.comp (M.fibre : ↥p.K →L[ℝ] rangeS M.dq)).comp φ, π.comp M.Dg⟩

theorem totStab_c (y : Fin k → ℝ) : (M.totStab φ π).c y = M.A (G.toBase 1 M.cen) (φ y : p.c.F 0) := rfl
theorem totStab_π (v : G 0) : (M.totStab φ π).π v = π (M.Dg v) := rfl

/-- The stabilization of the restriction. -/
def resStab : Stab (rangeS d.p) (rangeS d.q) (Fin k → ℝ) K := ⟨((M.fibre.trans (M.codEq d hq) : ↥p.K ≃L[ℝ] rangeS d.q) : ↥p.K →L[ℝ] rangeS d.q).comp φ, (π.comp p.T.subtypeL).comp ((M.tan.trans (M.domEq d hp)).symm : rangeS d.p →L[ℝ] ↥p.T)⟩

theorem resStab_pull : (M.resStab d hp hq φ π).pull (M.tan.trans (M.domEq d hp)) (M.fibre.trans (M.codEq d hq)) = ⟨φ, π.comp p.T.subtypeL⟩ := by
  refine congrArg₂ Stab.mk (ContinuousLinearMap.ext fun y => ?_) (ContinuousLinearMap.ext fun v => ?_)
  · exact ContinuousLinearEquiv.symm_apply_apply _ _
  · exact congrArg (fun z : ↥p.T => π z) (ContinuousLinearEquiv.symm_apply_apply _ _)

/-- The total gluing maps with the summand of the filler first. -/
def swA {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {L : E →L[ℝ] F} (d : FillData L) : E ≃L[ℝ] (LinearMap.ker (d.p : E →ₗ[ℝ] E) × rangeS d.p) := d.totA.trans (ContinuousLinearEquiv.prodComm ℝ _ _)

/-- The total gluing maps with the summand of the filler first. -/
def swG {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {L : E →L[ℝ] F} (d : FillData L) : F ≃L[ℝ] (LinearMap.ker (d.q : F →ₗ[ℝ] F) × rangeS d.q) := d.totG.trans (ContinuousLinearEquiv.prodComm ℝ _ _)

theorem swA_intertwines {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {L : E →L[ℝ] F} (d : FillData L) (hL : L.IsFredholm) (v : E) :
    (Orientation.prodOp d.isoOp (d.resOp hL)).1 (swA d v) = swG d ((⟨L, hL⟩ : FredholmOp E F).1 v) := congrArg Prod.swap (d.tot_intertwines hL v)

theorem totStab_pull : ((M.resStab d hp hq φ π).sumL (LinearMap.ker (d.p : G 0 →ₗ[ℝ] G 0)) (LinearMap.ker (d.q : F' 0 →ₗ[ℝ] F' 0))).pull (swA d) (swG d) = M.totStab φ π := by
  refine congrArg₂ Stab.mk (ContinuousLinearMap.ext fun y => ?_) (ContinuousLinearMap.ext fun v => ?_)
  · change (swG d).symm (0, (M.fibre.trans (M.codEq d hq)) (φ y)) = _
    rw [ContinuousLinearEquiv.symm_apply_eq]
    set w : rangeS d.q := (M.fibre.trans (M.codEq d hq)) (φ y) with hw
    have h1 : d.q (w : F' 0) = w := by obtain ⟨z, hz⟩ := w.2; rw [← hz]; exact d.idem_q z
    have h2 : (FillData.split d.q d.idem_q (w : F' 0)).2 = 0 := Subtype.ext ((congrArg (fun z => (w : F' 0) - z) h1).trans (sub_self _))
    change _ = Prod.swap (d.totG (w : F' 0))
    refine Prod.ext (h2.symm : (0 : LinearMap.ker (d.q : F' 0 →ₗ[ℝ] F' 0)) = (d.totG (w : F' 0)).2) ?_
    change w = (d.totG (w : F' 0)).1
    rw [d.totG_fst, h2, map_zero, sub_zero]
    exact Subtype.ext h1.symm
  · change π (M.Dg (d.p v)) = π (M.Dg v)
    rw [hp, M.Dg_dr]

include hp hq in
/-- **If `(φ, π)` stabilizes `T`, then `(A φ, π Dg)` stabilizes `L`.** -/
theorem totStab_good {T : FredholmOp ↥p.T ↥p.K} (h : ∀ q, M.A (G.toBase 1 M.cen) (T.1 ⟨M.Dg q, M.Dg_mem q⟩ : p.c.F 0) = L (M.dr q)) (hT : (⟨φ, π.comp p.T.subtypeL⟩ : Stab ↥p.T ↥p.K (Fin k → ℝ) K).Good T) :
    (M.resStab d hp hq φ π).Good (d.resOp hL) ∧ (M.totStab φ π).Good ⟨L, hL⟩ := by
  have h1 : (M.resStab d hp hq φ π).Good (d.resOp hL) := (Stab.pull_good_iff (M.resOp_stabT hL d hp hq h)).1 (by rw [resStab_pull]; exact hT)
  refine ⟨h1, ?_⟩
  rw [← M.totStab_pull d hp hq φ π, Stab.pull_good_iff (swA_intertwines d hL)]
  exact Stab.Good.sumL d.isIso_isoOp h1

theorem par_of_isIso {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : FredholmOp E F} (h : IsIso T) : par T = 0 := by
  have h1 : LinearMap.ker (T.1 : E →ₗ[ℝ] F) = ⊥ := LinearMap.ker_eq_bot.2 h.1
  have h2 : LinearMap.range (T.1 : E →ₗ[ℝ] F) = ⊤ := LinearMap.range_eq_top.2 h.2
  have h3 : finrank ℝ (Ker T) = 0 := by change finrank ℝ (LinearMap.ker (T.1 : E →ₗ[ℝ] F)) = 0; rw [h1, finrank_bot]
  have h4 : finrank ℝ (Coker T) = 0 := by
    have : Subsingleton (F ⧸ LinearMap.range (T.1 : E →ₗ[ℝ] F)) := Submodule.Quotient.subsingleton_iff.2 h2
    exact finrank_zero_of_subsingleton
  rw [par, h3, h4]

include hp hq in
/-- **The reading by `(A φ, π Dg)`** of an orientation `o` of `L` is the reading by `(φ, π)` of the orientation of `T` which corresponds to the orientation `d.orn o` of the restriction. -/
theorem read_totStab {T : FredholmOp ↥p.T ↥p.K} (h : ∀ q, M.A (G.toBase 1 M.cen) (T.1 ⟨M.Dg q, M.Dg_mem q⟩ : p.c.F 0) = L (M.dr q)) (hT : (⟨φ, π.comp p.T.subtypeL⟩ : Stab ↥p.T ↥p.K (Fin k → ℝ) K).Good T) (h' : (M.totStab φ π).Good ⟨L, hL⟩)
    (o : Orientation.Or (⟨L, hL⟩ : FredholmOp (G 0) (F' 0))) (r : Orientation.Or T) (hr : conjOr (M.tan.trans (M.domEq d hp)) (M.fibre.trans (M.codEq d hq)) (M.resOp_stabT hL d hp hq h) r = d.orn hL o) : Stab.read h' o = Stab.read hT r := by
  obtain ⟨h1, -⟩ := M.totStab_good hL d hp hq φ π h hT
  have h2 : ((M.resStab d hp hq φ π).pull (M.tan.trans (M.domEq d hp)) (M.fibre.trans (M.codEq d hq))).Good T := (Stab.pull_good_iff (M.resOp_stabT hL d hp hq h)).2 h1
  have e1 : Stab.read h1 (d.orn hL o) = Stab.read hT r := by
    rw [← hr, Stab.read_pull (M.resOp_stabT hL d hp hq h) h2 h1]
    exact Stab.read_cast (M.resStab_pull d hp hq φ π) h2 hT r
  have h3 := Stab.Good.sumL d.isIso_isoOp h1
  have h4 := (Stab.pull_good_iff (swA_intertwines d hL)).2 h3
  have e2 : conjOr (swA d) (swG d) (swA_intertwines d hL) o = sumRay (unitOr d.isIso_isoOp) (d.orn hL o) := by
    have a1 : ∀ v, (Orientation.prodOp d.isoOp (d.resOp hL)).1 (ContinuousLinearEquiv.prodComm ℝ _ _ v) = ContinuousLinearEquiv.prodComm ℝ _ _ ((Orientation.prodOp (d.resOp hL) d.isoOp).1 v) := fun _ => rfl
    have a2 := sumRay_swap a1 (d.orn hL o) (unitOr d.isIso_isoOp)
    rw [par_of_isIso d.isIso_isoOp, Nat.mul_zero, sgn_of_even (by simp : Even 0), d.sumRay_orn hL o] at a2
    exact (conjOr_conjOr _ _ (d.tot_intertwines hL) _ _ a1 (swA_intertwines d hL) o).symm.trans a2
  rw [← e1, ← Stab.read_sumL d.isIso_isoOp h1 h3, ← e2, Stab.read_pull (swA_intertwines d hL) h4 h3]
  exact Stab.read_cast (M.totStab_pull d hp hq φ π).symm h' h4 o

end Tot

end RetractParam

end SFT
