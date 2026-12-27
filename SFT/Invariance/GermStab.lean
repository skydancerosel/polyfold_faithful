import SFT.Hamiltonian.FaceBlockChart

/-!
# The linearizations of `f + S` along a germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

Let `𝔤` be a germ of variations of a point `x` together with its parts `x_b`, compatible with the section `f`. Let `S`, `S_b` be sc⁺-sections with `(f + S)(x) = 0`, `(f + S_b)(x_b) = 0`, such that near `0` the restriction of `S(g(u))` to the part `b` is `S_b(g_b(u))` and the values
`n_y` of `S(g(u))` are `0`. No solution and no perturbation occurs.

* `stabT_scDeriv`: `(f + S)'(x) (Dg(0) v)` is the derivative of `u ↦ (f + S)(g(u))`.
* **`PartGerm.res_stabT`**, **`PartGerm.val_stabT`**: `(f + S)'(x)` restricts along the germ to the operators `(f + S_b)'(x_b)`, and its values `n_y` are the unperturbed ones.
* **`PartGerm.related_stabT`**: the operators are related in the sense of `BlockData`.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module

noncomputable section

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-- **The derivative of `f + S` along a germ** through the point `x`. -/
theorem stabT_scDeriv (hf : A.B.IsScFredholmSection f) {x : A.Obj} (p : ChartPoint A.B x) {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {g : V 0 → p.c.φ.model.E 0} (hg : IsScSmooth U g) (hgO : MapsTo g U p.c.φ.model.O)
    (hg0 : g 0 = p.c.φ x) {S : A.Obj → A.W} (hS : A.B.IsScPlusSection S) (hz : IsZeroAt A.P (sectionAdd A.P f S) x) (v : V 0) (hv : scDeriv U g 0 v ∈ p.T) :
    IsScSmooth (E := V) (F := p.c.F) U (fun u => p.c.principal f (g u) + p.c.principal S (g u)) ∧ p.c.principal f (g 0) + p.c.principal S (g 0) = 0 ∧
      (p.stabT hf hS hz ⟨scDeriv U g 0 v, hv⟩ : p.c.F 0) = scDeriv (E := V) (F := p.c.F) U (fun u => p.c.principal f (g u) + p.c.principal S (g u)) 0 v := by
  have hfs := hf.isScSmooth.sectionAdd hS
  have hUr := relOpen_univ hU
  have hgU : MapsTo g U p.c.U := fun u hu => mem_U_of_mem_O p.c.isRetraction (p.c.r_image ▸ hgO hu)
  have h1U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hr : ∀ u ∈ U, r p.c.R (g u) = g u := fun u hu => StrongRetr.r_eq_self p.c.isRetraction (p.c.r_image ▸ hgO hu)
  have ht : ∀ u ∈ U, (p.c.principal (sectionAdd A.P f S) ∘ r p.c.R) (g u) = p.c.principal f (g u) + p.c.principal S (g u) := fun u hu => by
    change p.c.principal _ (r p.c.R (g u)) = _
    rw [hr u hu, p.c.principal_sectionAdd hf.isScSmooth.1 hS.1 (hgO hu)]
  have e0 : levelMap g 1 0 = p.z := by
    apply p.c.φ.model.E.toBase_injective 1
    rw [hg.isSc1.isSc0.toBase_levelMap h1U, map_zero, hg0, p.toBase_z]
  have hs : IsScSmooth (E := V) (F := p.c.F) U ((p.c.principal (sectionAdd A.P f S) ∘ r p.c.R) ∘ g) := IsScSmooth.comp hUr.isScDomain p.c.relOpen.isScDomain (isScSmooth_principal_comp_r hfs p.isChart) hg hgU
  have hs' := hs.congr hUr.isScDomain ht
  refine ⟨hs', ?_, ?_⟩
  · rw [← ht 0 h0]
    change p.c.principal _ (r p.c.R (g 0)) = 0
    rw [hr 0 h0, hg0]
    exact (p.c.isZeroAt_iff hfs.1 p.mem_source).1 hz
  · rw [ChartPoint.coe_stabT, linAt_apply]
    have h2 := scDeriv_comp_apply' (G := p.c.F) hUr p.c.relOpen hg.isSc1 (hfs.isSc1_principal_comp_r p.isChart) hgU h1U v
    rw [e0] at h2
    refine h2.trans ?_
    exact congrArg (fun T : V 0 →L[ℝ] p.c.F 0 => T v) (scDeriv_congr hUr.isScDomain hs.isSc1 ht h1U).symm

namespace PartGerm

variable {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)
  (hf : A.B.IsScFredholmSection f) {S : A.Obj → A.W} (hS : A.B.IsScPlusSection S) (hz : IsZeroAt A.P (sectionAdd A.P f S) (A.X.PObj.levelVal 1 x))
  {Sb : B → A.Obj → A.W} (hSb : ∀ b, A.B.IsScPlusSection (Sb b)) (hzb : ∀ b, IsZeroAt A.P (sectionAdd A.P f (Sb b)) (A.X.PObj.levelVal 1 (xb b)))

/-- **`(f + S)'(x)` restricts to `(f + S_b)'(x_b)`.** -/
theorem res_stabT (hn : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, 𝔤.n b u (𝔤.c.principal S (𝔤.g u)) = (𝔤.cb b).principal (Sb b) (𝔤.gb b u)) (v : 𝔤.V 0) (b : B) :
    𝔤.res hx hxb b ((𝔤.point hx).stabT hf hS hz (𝔤.dg hx v)) = (𝔤.pointb hxb b).stabT hf (hSb b) (hzb b) (𝔤.dgb hxb b v) := by
  refine Subtype.ext ?_
  obtain ⟨s1, s0, s2⟩ := stabT_scDeriv hf (𝔤.point hx) 𝔤.isOpen 𝔤.zero_mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero hS hz v (𝔤.dg hx v).2
  obtain ⟨t1, -, t2⟩ := stabT_scDeriv hf (𝔤.pointb hxb b) 𝔤.isOpen 𝔤.zero_mem (𝔤.smooth_gb b) (𝔤.maps_gb b) (𝔤.gb_zero b) (hSb b) (hzb b) v (𝔤.dgb hxb b v).2
  refine Eq.trans ?_ t2.symm
  refine (congrArg (𝔤.n b 0) s2).trans (((scDeriv_linear_comp 𝔤.isOpen 𝔤.zero_mem (𝔤.smooth_n b) s1 s0).2 v).symm.trans ?_)
  obtain ⟨U', hU', hU'o, h0'⟩ := _root_.eventually_nhds_iff.1 hn
  have h1 : (0 : 𝔤.V 1) ∈ 𝔤.V.lvlSet (𝔤.U ∩ U') 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact ⟨𝔤.zero_mem, h0'⟩
  refine congrArg (fun T : 𝔤.V 0 →L[ℝ] (𝔤.cb b).F 0 => T v) (scDeriv_eq_of_eqOn_relOpen (relOpen_univ (𝔤.isOpen.inter hU'o)) (isScSmooth_linear_comp 𝔤.isOpen (𝔤.smooth_n b) s1).isSc1 t1.isSc1 inter_subset_left inter_subset_left (fun u hu => ?_) h1)
  exact (map_add (𝔤.n b u) _ _).trans (congrArg₂ (· + ·) (𝔤.n_f b u hu.1) (hU' u hu.2 b))

/-- **The values `n_y` of `(f + S)'(x)` are the unperturbed ones.** -/
theorem val_stabT (hY : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ y, 𝔤.nY y u (𝔤.c.principal S (𝔤.g u)) = 0) (v : 𝔤.V 0) (y : Y) :
    𝔤.val hx y ((𝔤.point hx).stabT hf hS hz (𝔤.dg hx v)) = 𝔤.dY f y v := by
  obtain ⟨s1, s0, s2⟩ := stabT_scDeriv hf (𝔤.point hx) 𝔤.isOpen 𝔤.zero_mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero hS hz v (𝔤.dg hx v).2
  refine (congrArg (𝔤.nY y 0) s2).trans (((scDeriv_linear_comp 𝔤.isOpen 𝔤.zero_mem (𝔤.smooth_nY y) s1 s0).2 v).symm.trans ?_)
  obtain ⟨U', hU', hU'o, h0'⟩ := _root_.eventually_nhds_iff.1 hY
  have h1 : (0 : 𝔤.V 1) ∈ 𝔤.V.lvlSet (𝔤.U ∩ U') 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact ⟨𝔤.zero_mem, h0'⟩
  have hUr := relOpen_univ 𝔤.isOpen
  have t1 : IsScSmooth (E := 𝔤.V) (F := 𝔤.c.F) 𝔤.U (fun u => 𝔤.c.principal f (𝔤.g u)) := by
    refine (IsScSmooth.comp hUr.isScDomain 𝔤.c.relOpen.isScDomain (isScSmooth_principal_comp_r hf.isScSmooth 𝔤.isChart) 𝔤.smooth_g fun u hu => mem_U_of_mem_O 𝔤.c.isRetraction (𝔤.c.r_image ▸ 𝔤.maps_g hu)).congr hUr.isScDomain fun u hu => ?_
    exact congrArg (𝔤.c.principal f) (StrongRetr.r_eq_self 𝔤.c.isRetraction (𝔤.c.r_image ▸ 𝔤.maps_g hu))
  refine congrArg (fun T : 𝔤.V 0 →L[ℝ] (G y) 0 => T v) (scDeriv_eq_of_eqOn_relOpen (relOpen_univ (𝔤.isOpen.inter hU'o)) (isScSmooth_linear_comp 𝔤.isOpen (𝔤.smooth_nY y) s1).isSc1 (isScSmooth_linear_comp 𝔤.isOpen (𝔤.smooth_nY y) t1).isSc1 inter_subset_left inter_subset_left (fun u hu => ?_) h1)
  exact (map_add (𝔤.nY y u) _ _).trans ((congrArg (_ + ·) (hU' u hu.2 y)).trans (add_zero _))

/-- **The linearizations of `f + S` and `f + S_b` are related** in the splitting at the face. -/
theorem related_stabT [Fintype B] (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0)
    (hn : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, 𝔤.n b u (𝔤.c.principal S (𝔤.g u)) = (𝔤.cb b).principal (Sb b) (𝔤.gb b u)) (hY : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ y, 𝔤.nY y u (𝔤.c.principal S (𝔤.g u)) = 0) :
    (𝔤.blockData hx hxb honto ρ hρ h0).Related ((𝔤.point hx).stabT hf hS hz) (ContinuousLinearMap.piMap fun b => (𝔤.pointb hxb b).stabT hf (hSb b) (hzb b)) :=
  fun v => ⟨funext fun b => 𝔤.res_stabT hx hxb hf hS hz hSb hzb hn v b, funext fun y => 𝔤.val_stabT hx hf hS hz hY v y⟩

end PartGerm

end SBLocalization

end Polyfold
