import SFT.Building.RetractBundle
import SFT.Orientation.Glue
import Polyfold.Chapter6.SectionOrientation

/-!
# The space `Lin(f, x)` in a parametrization of the base and of the fibres

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 6.2.1 and 6.6.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

Let `c` be a strong bundle chart around `x` with the model `O`. A parametrization of `O` near `φ(x)` by an sc-Banach space `G` is an sc-smooth map `g` from a relatively open set of a partial quadrant of `G` onto a neighbourhood of `φ(x)` in `O` with an
sc-smooth inverse, together with a strong family of maps of the fibres onto an sc-Banach space `F'`.

* `ChartParam`: these data; `ChartParam.tan`: the isomorphism `T_zO ≅ G`, the inverse of `Dg`; `ChartParam.fibre`: the isomorphism `K_z ≅ F'`.
* **`ChartParam.isCompact_sub`**: for `L ∈ Lin(f, x)` the operator `L`, read in these isomorphisms, differs by a compact operator from the derivative of `u ↦ A(u) f̂(g(u))`. The value `f(x)` need not be `0`.
* **`ChartParam.toOrx`**: so an orientation of any Fredholm operator which differs from this derivative by a compact operator gives an orientation of `DET(f, x)`; `ChartParam.toOrx_eq_iff`: it is given by its value at any `L ∈ Lin(f, x)`; `ChartParam.toOrx_tr`: only the class of the operator matters.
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

/-! ## 1. Parametrizations -/

/-- **A parametrization of the model near the point**, by a relatively open subset of a partial quadrant of `G`, with maps of the fibres to `F'`. -/
structure ChartParam (p : ChartPoint B x) (G F' : ScBanach) (C : Set (G 0)) where
  W : Set (G 0)
  relOpen : IsRelOpenInQuadrant G C W
  cen : G 1
  cen_mem : G.toBase 1 cen ∈ W
  g : G 0 → p.c.φ.model.E 0
  smooth_g : IsScSmooth (E := G) (F := p.c.φ.model.E) W g
  maps_g : MapsTo g W p.c.φ.model.O
  g_cen : g (G.toBase 1 cen) = p.c.φ x
  N : Set (p.c.φ.model.E 0)
  isOpen_N : IsOpen N
  g_mem_N : ∀ u ∈ W, g u ∈ N
  inv : p.c.φ.model.E 0 → G 0
  smooth_inv : IsScSmooth (E := p.c.φ.model.E) (F := G) (p.c.U ∩ r p.c.R ⁻¹' N) (inv ∘ r p.c.R)
  inv_g : ∀ u ∈ W, inv (g u) = u
  g_inv : ∀ w ∈ p.c.φ.model.O ∩ N, inv w ∈ W ∧ g (inv w) = w
  A : G 0 → p.c.F 0 →L[ℝ] F' 0
  smooth_A : ScFibMap (E := G) (F := p.c.F) (F' := F') W A
  Bc : F' 0 →L[ℝ] p.c.F 0
  Bc_mem : ∀ η, Bc η ∈ p.K
  Bc_A : ∀ k ∈ p.K, Bc (A (G.toBase 1 cen) k) = k
  A_Bc : ∀ η, A (G.toBase 1 cen) (Bc η) = η

namespace ChartParam

variable {p : ChartPoint B x} {G F' : ScBanach} {C : Set (G 0)} (M : ChartParam p G F' C)

lemma r_g {u : G 0} (hu : u ∈ M.W) : r p.c.R (M.g u) = M.g u := r_eq_self p.c.isRetraction (p.c.r_image ▸ M.maps_g hu)

lemma levelMap_g : levelMap (E := G) (F := p.c.φ.model.E) M.g 1 M.cen = p.z := levelMap_eq_of_toBase_eq (p.toBase_z.trans M.g_cen.symm)

lemma maps_U : MapsTo M.g M.W p.c.U := fun _ hu => mem_U_of_mem_O p.c.isRetraction (p.c.r_image ▸ M.maps_g hu)

lemma relOpen_N : IsRelOpenInQuadrant p.c.φ.model.E p.c.φ.model.C (p.c.U ∩ r p.c.R ⁻¹' M.N) := (p.c.isRetraction.baseRetraction p.c.relOpen).relOpen_inter_preimage M.isOpen_N

lemma maps_N : MapsTo M.g M.W (p.c.U ∩ r p.c.R ⁻¹' M.N) := fun u hu => ⟨M.maps_U hu, by change r p.c.R (M.g u) ∈ M.N; rw [M.r_g hu]; exact M.g_mem_N u hu⟩

/-- The derivative of the parametrization at the centre. -/
def Dg : G 0 →L[ℝ] p.c.φ.model.E 0 := scDeriv (E := G) (F := p.c.φ.model.E) M.W M.g M.cen

/-- The derivative of the inverse. -/
def Di : p.c.φ.model.E 0 →L[ℝ] G 0 := scDeriv (E := p.c.φ.model.E) (F := G) (p.c.U ∩ r p.c.R ⁻¹' M.N) (M.inv ∘ r p.c.R) p.z

lemma cen_lvl : M.cen ∈ G.lvlSet M.W 1 := M.cen_mem

lemma z_lvl : p.z ∈ p.c.φ.model.E.lvlSet (p.c.U ∩ r p.c.R ⁻¹' M.N) 1 := by
  have h := M.maps_N M.cen_mem
  rw [M.g_cen, ← p.toBase_z] at h
  exact h

theorem Dg_mem (q : G 0) : M.Dg q ∈ p.T := by
  refine ⟨M.Dg q, ?_⟩
  have h1 := scDeriv_comp_apply' (G := p.c.φ.model.E) M.relOpen p.c.relOpen M.smooth_g.isSc1 (r_isScSmooth p.c.relOpen p.c.isRetraction).isSc1 M.maps_U M.cen_lvl q
  rw [M.levelMap_g] at h1
  refine h1.trans ?_
  have h2 : IsSc1 M.W (r p.c.R ∘ M.g) := (IsScSmooth.comp M.relOpen.isScDomain p.c.relOpen.isScDomain (r_isScSmooth p.c.relOpen p.c.isRetraction) M.smooth_g M.maps_U).isSc1
  exact congrArg (fun T : G 0 →L[ℝ] p.c.φ.model.E 0 => T q) (scDeriv_eq_of_eqOn_relOpen M.relOpen h2 M.smooth_g.isSc1 subset_rfl subset_rfl (fun u hu => M.r_g hu) M.cen_lvl)

theorem Di_Dg (q : G 0) : M.Di (M.Dg q) = q := by
  have h1 := scDeriv_comp_eq_self M.relOpen M.relOpen_N M.smooth_g.isSc1 M.smooth_inv.isSc1 M.maps_N (fun u hu => by
    change M.inv (r p.c.R (M.g u)) = u
    rw [M.r_g hu, M.inv_g u hu]) M.cen_lvl q
  rwa [M.levelMap_g] at h1

theorem Dg_Di {v : p.c.φ.model.E 0} (hv : v ∈ p.T) : M.Dg (M.Di v) = v := by
  have hO := M.relOpen_N
  have hm : MapsTo (M.inv ∘ r p.c.R) (p.c.U ∩ r p.c.R ⁻¹' M.N) M.W := fun u hu => (M.g_inv _ ⟨p.c.r_mem_O hu.1, hu.2⟩).1
  have h1 := scDeriv_comp_apply' (G := p.c.φ.model.E) hO M.relOpen M.smooth_inv.isSc1 M.smooth_g.isSc1 hm M.z_lvl v
  have h0 : levelMap (E := p.c.φ.model.E) (F := G) (M.inv ∘ r p.c.R) 1 p.z = M.cen := levelMap_eq_of_toBase_eq (by
    change _ = M.inv (r p.c.R _)
    rw [p.toBase_z, ← M.g_cen, M.r_g M.cen_mem, M.inv_g _ M.cen_mem])
  rw [h0] at h1
  refine h1.trans ?_
  have h2 : IsSc1 (p.c.U ∩ r p.c.R ⁻¹' M.N) (M.g ∘ (M.inv ∘ r p.c.R)) := (IsScSmooth.comp hO.isScDomain M.relOpen.isScDomain M.smooth_g M.smooth_inv hm).isSc1
  have h3 := scDeriv_eq_of_eqOn_relOpen hO h2 (r_isScSmooth p.c.relOpen p.c.isRetraction).isSc1 subset_rfl inter_subset_left (fun u hu => (M.g_inv _ ⟨p.c.r_mem_O hu.1, hu.2⟩).2) M.z_lvl
  rw [h3]
  obtain ⟨w, rfl⟩ := hv
  exact scDeriv_r_idem_at p.c.relOpen p.c.isRetraction p.mem_O w

/-- **The isomorphism `T_zO ≅ G`**; its inverse is the derivative of the parametrization. -/
def tan : ↥p.T ≃L[ℝ] G 0 := ContinuousLinearEquiv.equivOfInverse (M.Di.comp p.T.subtypeL) (M.Dg.codRestrict p.T M.Dg_mem) (fun v => Subtype.ext (M.Dg_Di v.2)) M.Di_Dg

/-- **The isomorphism `K_z ≅ F'`.** -/
def fibre : ↥p.K ≃L[ℝ] F' 0 := ContinuousLinearEquiv.equivOfInverse ((M.A (G.toBase 1 M.cen)).comp p.K.subtypeL) (M.Bc.codRestrict p.K M.Bc_mem) (fun k => Subtype.ext (M.Bc_A _ k.2)) M.A_Bc

@[simp] theorem tan_symm_apply (q : G 0) : ((M.tan.symm q : ↥p.T) : p.c.φ.model.E 0) = scDeriv (E := G) (F := p.c.φ.model.E) M.W M.g M.cen q := rfl

@[simp] theorem fibre_apply (k : ↥p.K) : M.fibre k = M.A (G.toBase 1 M.cen) k := rfl

/-! ## 2. The derivative of the section -/

/-- The section in the parametrization. -/
def sect (f : X → Y) (u : G 0) : F' 0 := M.A u (p.c.principal f (M.g u))

lemma isScSmooth_principal_r (hf : B.IsScSmoothSection f) : IsScSmooth (E := p.c.φ.model.E) (F := p.c.F) p.c.U (p.c.principal f ∘ r p.c.R) :=
  (((hf.isScSmoothRetractMap p.isChart).comp_isScSmooth (p.c.isRetraction.baseRetraction p.c.relOpen) p.c.base_retract).snd p.c.relOpen.isScDomain).congr p.c.relOpen.isScDomain fun _ _ => rfl

/-- The families of the fibres applied to a section. -/
lemma isScSmooth_apply {t : G 0 → p.c.F 0} (ht : IsScSmooth (E := G) (F := p.c.F) M.W t) : IsScSmooth (E := G) (F := F') M.W fun u => M.A u (t u) :=
  IsScSmooth.comp (f := scPair (E := G) (F := G) (G := p.c.F) id t) M.relOpen.isScDomain (M.relOpen.prod_univ p.c.F).isScDomain M.smooth_A.zero ((isScSmooth_id M.relOpen.isScDomain).scPair M.relOpen.isScDomain ht) fun _ hu => ⟨hu, mem_univ _⟩

lemma isScSmooth_principal (hf : B.IsScSmoothSection f) : IsScSmooth (E := G) (F := p.c.F) M.W fun u => p.c.principal f (M.g u) :=
  (IsScSmooth.comp M.relOpen.isScDomain p.c.relOpen.isScDomain (isScSmooth_principal_r hf) M.smooth_g M.maps_U).congr M.relOpen.isScDomain fun u hu => by
    change p.c.principal f (r p.c.R (M.g u)) = _; rw [M.r_g hu]

theorem isScSmooth_sect (hf : B.IsScSmoothSection f) : IsScSmooth (E := G) (F := F') M.W (M.sect f) := M.isScSmooth_apply (M.isScSmooth_principal hf)

/-- **The derivative of the section at the centre**, in the parametrization. -/
def lin (f : X → Y) : G 0 →L[ℝ] F' 0 := scDeriv (E := G) (F := F') M.W (M.sect f) M.cen

/-- At a zero of `t` the derivative of `A(u) t(u)` is `A Dt`. -/
lemma scDeriv_apply_zero {t : G 0 → p.c.F 0} (ht : IsScSmooth (E := G) (F := p.c.F) M.W t) (h0 : t (G.toBase 1 M.cen) = 0) (q : G 0) :
    scDeriv (E := G) (F := F') M.W (fun u => M.A u (t u)) M.cen q = M.A (G.toBase 1 M.cen) (scDeriv (E := G) (F := p.c.F) M.W t M.cen q) := by
  have hp : IsSc1 (F := G.prod p.c.F) M.W (scPair (E := G) (F := G) (G := p.c.F) id t) := ((isScSmooth_id M.relOpen.isScDomain).scPair M.relOpen.isScDomain ht).isSc1
  have h1 := scDeriv_comp_apply' (G := F') M.relOpen (M.relOpen.prod_univ p.c.F) hp M.smooth_A.zero.isSc1 (fun _ hu => ⟨hu, mem_univ _⟩) M.cen_lvl q
  have h2 : levelMap (E := G) (F := G.prod p.c.F) (scPair (E := G) (F := G) (G := p.c.F) id t) 1 M.cen = ((M.cen, 0) : (G.prod p.c.F) 1) := levelMap_eq_of_toBase_eq (by
    rw [ScBanach.prod_toBase, map_zero]; exact Prod.ext rfl h0.symm)
  rw [h2, scDeriv_scPair M.relOpen (isScSmooth_id M.relOpen.isScDomain).isSc1 ht.isSc1 M.cen_lvl, ContinuousLinearMap.prod_apply,
    scDeriv_fiber_of_vanishing M.relOpen M.smooth_A.zero.isSc1 M.cen_lvl (fun u hu => ⟨hu, mem_univ _⟩) (fun k => ⟨M.cen_mem, mem_univ _⟩) (fun u _ => map_zero _) (M.A (G.toBase 1 M.cen)) fun _ => rfl] at h1
  exact h1.symm

/-- **The operators of `Lin(f, x)` in the parametrization** are the derivative of the section up to compact operators. -/
theorem isCompact_sub (hf : B.IsScSmoothSection f) {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) : IsCompactOperator (M.lin f ∘L (M.tan : ↥p.T →L[ℝ] G 0) - (M.fibre : ↥p.K →L[ℝ] F' 0) ∘L L) := by
  obtain ⟨s, hs, hx, a, ha, hL⟩ := hL
  have hfs := hf.sectionAdd hs
  set t : G 0 → p.c.F 0 := fun u => p.c.principal (sectionAdd P f s) (M.g u) with ht
  have t1 : IsScSmooth (E := G) (F := p.c.F) M.W t := M.isScSmooth_principal hfs
  have t0 : t (G.toBase 1 M.cen) = 0 := by rw [ht]; change p.c.principal _ (M.g _) = 0; rw [M.g_cen]; exact (p.c.isZeroAt_iff hfs.1 p.mem_source).1 hx
  -- the sc⁺-section
  have hlift : IsScSmooth (F := p.c.F.shift) p.c.U (p.c.principalLift s ∘ r p.c.R) :=
    (((hs.isScSmoothRetractMap_one p.isChart).comp_isScSmooth (p.c.isRetraction.baseRetraction p.c.relOpen) p.c.base_retract).snd p.c.relOpen.isScDomain).congr p.c.relOpen.isScDomain fun _ _ => rfl
  have l1 : IsScSmooth (E := G) (F := p.c.F.shift) M.W ((p.c.principalLift s ∘ r p.c.R) ∘ M.g) := IsScSmooth.comp M.relOpen.isScDomain p.c.relOpen.isScDomain hlift M.smooth_g M.maps_U
  obtain ⟨A₁, a1, a2⟩ := M.smooth_A.one
  have l2 : IsScSmooth (E := G) (F := F'.shift) M.W fun u => A₁ (u, (p.c.principalLift s ∘ r p.c.R) (M.g u)) :=
    IsScSmooth.comp (f := scPair (E := G) (F := G) (G := p.c.F.shift) id ((p.c.principalLift s ∘ r p.c.R) ∘ M.g)) M.relOpen.isScDomain (M.relOpen.prod_univ p.c.F.shift).isScDomain a1 ((isScSmooth_id M.relOpen.isScDomain).scPair M.relOpen.isScDomain l1)
      fun _ hu => ⟨hu, mem_univ _⟩
  have hsum := scDeriv_add_toBase_one_apply M.relOpen (g := M.sect f) (g' := fun u => M.A u (t u)) (h := fun u => A₁ (u, (p.c.principalLift s ∘ r p.c.R) (M.g u))) (M.isScSmooth_sect hf).isSc1 (M.isScSmooth_apply t1).isSc1 l2.isSc1
    (fun u hu => by
      have hO := M.maps_g hu
      rw [a2 u hu, Function.comp_apply, M.r_g hu, hs.toBase_principalLift p.isChart hO, sect, ← map_add, ← p.c.principal_sectionAdd hf.1 hs.1 hO]) M.cen_lvl
  set K₁ : G 0 →L[ℝ] F' 0 := (F'.toBase 1).comp (scDeriv (E := G) (F := F'.shift) M.W (fun u => A₁ (u, (p.c.principalLift s ∘ r p.c.R) (M.g u))) M.cen) with hK₁
  have k1 : IsCompactOperator K₁ := ((F'.incl_isCompactOperator 0).clm_comp (F'.toBase 0)).comp_clm _
  have k2 : IsCompactOperator ((M.fibre : ↥p.K →L[ℝ] F' 0) ∘L a) := ha.isCompactOperator.clm_comp (M.fibre : ↥p.K →L[ℝ] F' 0)
  have e : M.lin f ∘L (M.tan : ↥p.T →L[ℝ] G 0) - (M.fibre : ↥p.K →L[ℝ] F' 0) ∘L L = -(K₁ ∘L (M.tan : ↥p.T →L[ℝ] G 0) + (M.fibre : ↥p.K →L[ℝ] F' 0) ∘L a) := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨q, rfl⟩ := M.tan.symm.surjective v
    have h1 : (L (M.tan.symm q) : p.c.F 0) = scDeriv (E := G) (F := p.c.F) M.W t M.cen q + (a (M.tan.symm q) : p.c.F 0) := by
      rw [hL, linAt_apply, tan_symm_apply]
      have h2 := scDeriv_comp_apply' (G := p.c.F) M.relOpen p.c.relOpen M.smooth_g.isSc1 (hfs.isSc1_principal_comp_r p.isChart) M.maps_U M.cen_lvl q
      rw [M.levelMap_g] at h2
      rw [h2]
      congr 1
      exact congrArg (fun T : G 0 →L[ℝ] p.c.F 0 => T q) (scDeriv_eq_of_eqOn_relOpen M.relOpen (IsScSmooth.comp M.relOpen.isScDomain p.c.relOpen.isScDomain (isScSmooth_principal_r hfs) M.smooth_g M.maps_U).isSc1 t1.isSc1 subset_rfl subset_rfl
        (fun u hu => by change p.c.principal _ (r p.c.R (M.g u)) = _; rw [M.r_g hu]) M.cen_lvl)
    have h3 := hsum q
    rw [M.scDeriv_apply_zero t1 t0] at h3
    change M.lin f (M.tan (M.tan.symm q)) - M.A _ (L (M.tan.symm q) : p.c.F 0) = -(K₁ (M.tan (M.tan.symm q)) + M.A _ (a (M.tan.symm q) : p.c.F 0))
    rw [M.tan.apply_symm_apply, h1, map_add, h3]
    change M.lin f q - (M.lin f q + K₁ q + _) = _
    abel
  rw [e]
  exact ((k1.comp_clm _).add k2).neg

/-! ## 3. Orientations -/

variable {T : FredholmOp (G 0) (F' 0)}

/-- An operator of `Lin(f, x)` and an operator which differs from the derivative by a compact operator. -/
theorem near (hf : B.IsScFredholmSection f) {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) (h : IsCompactOperator (T.1 - M.lin f)) : Near M.tan M.fibre ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ T := by
  refine near_of_isCompact ?_
  have e : T.1 ∘L (M.tan : ↥p.T →L[ℝ] G 0) - (M.fibre : ↥p.K →L[ℝ] F' 0) ∘L L = (T.1 - M.lin f) ∘L (M.tan : ↥p.T →L[ℝ] G 0) + (M.lin f ∘L (M.tan : ↥p.T →L[ℝ] G 0) - (M.fibre : ↥p.K →L[ℝ] F' 0) ∘L L) := by
    rw [ContinuousLinearMap.sub_comp]; abel
  change IsCompactOperator (T.1 ∘L (M.tan : ↥p.T →L[ℝ] G 0) - (M.fibre : ↥p.K →L[ℝ] F' 0) ∘L L)
  rw [e]
  exact (h.comp_clm _).add (M.isCompact_sub hf.isScSmooth hL)

/-- **An operator which differs from the derivative of the section by a compact operator is Fredholm.** -/
theorem isFredholm_of (hf : B.IsScFredholmSection f) {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) {S : G 0 →L[ℝ] F' 0} (h : IsCompactOperator (S - M.lin f)) : S.IsFredholm := by
  let S₀ : FredholmOp (G 0) (F' 0) := conjOp M.tan M.fibre ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩
  have h1 := (M.isCompact_sub hf.isScSmooth hL).comp_clm (M.tan.symm : G 0 →L[ℝ] ↥p.T)
  have e : S = S₀.1 + ((S - M.lin f) + (M.lin f ∘L (M.tan : ↥p.T →L[ℝ] G 0) - (M.fibre : ↥p.K →L[ℝ] F' 0) ∘L L) ∘L (M.tan.symm : G 0 →L[ℝ] ↥p.T)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    change S v = M.fibre (L (M.tan.symm v)) + ((S v - M.lin f v) + (M.lin f (M.tan (M.tan.symm v)) - M.fibre (L (M.tan.symm v))))
    rw [M.tan.apply_symm_apply]; abel
  rw [e]
  exact isFredholm_add_isCompactOperator S₀.2 (h.add h1)

theorem glue_bijective {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] {A : E₁ ≃L[ℝ] E₂} {Γ : F₁ ≃L[ℝ] F₂} {T : FredholmOp E₁ F₁} {S : FredholmOp E₂ F₂} (h : Near A Γ T S) : Bijective (glue h) := by
  refine ⟨glue_injective h, fun r => ?_⟩
  obtain ⟨r', hr'⟩ := (Module.Ray.map (conjDetFiber A Γ (conjOp_spec A Γ T))).surjective (tr h.symm r)
  refine ⟨r', ?_⟩
  change tr h (Module.Ray.map (conjDetFiber A Γ (conjOp_spec A Γ T)) r') = r
  rw [hr', tr_trans (Cpt.symm h) h (Cpt.refl S), tr_self]

/-- **An orientation along `Lin(f, x)` is compatible with the transport.** -/
theorem tr_linSet (hf : B.IsScFredholmSection f) (o : p.Or f hf) {L L' : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) (hL' : L' ∈ p.linSet f)
    (k : Cpt ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ ⟨L', p.isFredholm_of_mem_linSet hf L' hL'⟩) : tr k (show Orientation.Or ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ from o ⟨L, hL⟩) = o ⟨L', hL'⟩ := by
  have : ContractibleSpace (p.linSet f) := (p.convex_linSet hf).contractibleSpace ⟨L, hL⟩
  let i : C(p.linSet f, FredholmOp ↥p.T ↥p.K) := fredholmIncl (p.isFredholm_of_mem_linSet hf)
  have ho : IsOrn i (fun b => o b) := (isOrn_iff i o.1).1 o.2
  exact tr_eq_of_isOrn (f := i) i.continuous ho ⟨L, hL⟩ ⟨L', hL'⟩ fun b => (p.isScPlusOp_sub_of_mem_linSet hf b.2 hL).isCompactOperator

/-- **The orientations of `DET(f, x)` in the parametrization**: for `L ∈ Lin(f, x)` and an operator `T` which differs from the derivative of the section by a compact operator, `o ↦ o(L)` read as an orientation of `T`. -/
def readOr (hf : B.IsScFredholmSection f) {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) (h : IsCompactOperator (T.1 - M.lin f)) : p.Or f hf ≃ Orientation.Or T :=
  (show p.Or f hf ≃ Orientation.Or ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ from p.orEquivRay hf hL).trans (Equiv.ofBijective (glue (M.near hf hL h)) (glue_bijective _))

/-- **The choice of `L` does not matter.** -/
theorem readOr_apply (hf : B.IsScFredholmSection f) {L L' : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) (hL' : L' ∈ p.linSet f) (h : IsCompactOperator (T.1 - M.lin f)) (o : p.Or f hf) :
    M.readOr hf hL h o = glue (M.near hf hL' h) (o ⟨L', hL'⟩) := by
  have k : Cpt ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ ⟨L', p.isFredholm_of_mem_linSet hf L' hL'⟩ := (p.isScPlusOp_sub_of_mem_linSet hf hL' hL).isCompactOperator
  rw [← tr_linSet hf o hL hL' k]
  change glue _ (o ⟨L, hL⟩) = _
  have n : Near (ContinuousLinearEquiv.refl ℝ ↥p.T) (ContinuousLinearEquiv.refl ℝ ↥p.K) ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ ⟨L', p.isFredholm_of_mem_linSet hf L' hL'⟩ := k
  have e1 : tr k (show Orientation.Or ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩ from o ⟨L, hL⟩) = glue n (o ⟨L, hL⟩) := ((glue_eq n (fun _ => rfl) k _).trans (congrArg (tr k) (conjOr_refl _ _))).symm
  rw [e1]
  exact ((glue_glue n (M.near hf hL' h) (M.near hf hL h) _).trans (glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _)).symm

/-- Another operator in the same class. -/
theorem readOr_tr (hf : B.IsScFredholmSection f) {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) {T' : FredholmOp (G 0) (F' 0)} (h : IsCompactOperator (T.1 - M.lin f)) (h' : IsCompactOperator (T'.1 - M.lin f)) (k : Cpt T T') (o : p.Or f hf) :
    M.readOr hf hL h' o = tr k (M.readOr hf hL h o) := (tr_trans _ k _ _).symm

variable [CompleteSpace (G 0)]

/-- **The orientation of `DET(f, x)` given by an orientation of `T`**, read in the chosen chart at `x`. -/
def toOrx (hf : B.IsScFredholmSection f) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) (h : IsCompactOperator (T.1 - M.lin f)) (o : Orientation.Or T) : Orx f hf x hx :=
  p.orTransfer (chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hx) hf hx ((M.readOr hf (p.linSet_nonempty hf hx hs).choose_spec h).symm o)

/-- **It is given by its value at any `L ∈ Lin(f, x)`.** -/
theorem toOrx_eq_iff (hf : B.IsScFredholmSection f) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) (h : IsCompactOperator (T.1 - M.lin f)) (o : Orientation.Or T) (r : p.Or f hf) {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) :
    M.toOrx hf hx hs h o = p.orTransfer (chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hx) hf hx r ↔ glue (M.near hf hL h) (r ⟨L, hL⟩) = o := by
  rw [toOrx, (p.orTransfer _ hf hx).injective.eq_iff, Equiv.symm_apply_eq, M.readOr_apply hf _ hL h r]
  exact eq_comm

theorem toOrx_injective (hf : B.IsScFredholmSection f) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) (h : IsCompactOperator (T.1 - M.lin f)) : Injective (M.toOrx hf hx hs h) :=
  (p.orTransfer _ hf hx).injective.comp (Equiv.injective _)

theorem toOrx_tr (hf : B.IsScFredholmSection f) (hx : x ∈ PX.smoothSet) (hs : B.HasScPlusSectionsThrough) {T' : FredholmOp (G 0) (F' 0)} (h : IsCompactOperator (T.1 - M.lin f)) (h' : IsCompactOperator (T'.1 - M.lin f)) (k : Cpt T T') (o : Orientation.Or T) :
    M.toOrx hf hx hs h' (tr k o) = M.toOrx hf hx hs h o := by
  unfold toOrx
  congr 1
  refine (Equiv.symm_apply_eq _).2 ?_
  rw [M.readOr_tr hf _ h h' k, Equiv.apply_symm_apply]

end ChartParam

end SFT
