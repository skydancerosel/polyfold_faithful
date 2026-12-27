import SFT.Hamiltonian.FaceBlockChart

/-!
# The values on the trivial cylinders along a germ of variations

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 6.2.1 and 15.3.5.

Let `𝔤` be a germ of variations of a point `x` together with its parts, and `n_y(u)` the values of the forms on the trivial cylinders. Along the germ the section `f` is the sum of its part `c₀(u)` on the trivial cylinders and a form which vanishes there, and `c₀(0) = 0`, since the trivial cylinders over `x` are holomorphic.

* **`VarGerm.dY_eq_of_split`**: then the derivative of `n_y(u) f(g(u))` at `u = 0` is `n_y(0) Dc₀(0)`.
* **`PartGerm.apply_dg_of_split`**: for a variation which is constant on the parts a related operator has the value `Dc₀(0)v`, a form on the trivial cylinders. So over the cylinders all related operators agree with the derivative of `f` along the cylinders.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module

noncomputable section

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid

variable {A : SEP.{u}} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}

namespace VarGerm

variable (𝔤 : VarGerm A x xb G) {f : A.Obj → A.W}

/-- The section along the germ is sc-smooth. -/
theorem smooth_section (hf : A.B.IsScSmoothSection f) : IsScSmooth (E := 𝔤.V) (F := 𝔤.c.F) 𝔤.U fun u => 𝔤.c.principal f (𝔤.g u) := by
  have hO : ∀ u ∈ 𝔤.U, 𝔤.g u ∈ r 𝔤.c.R '' 𝔤.c.U := fun u hu => 𝔤.c.r_image ▸ 𝔤.maps_g hu
  have h2 := IsScSmooth.comp (relOpen_univ 𝔤.isOpen).isScDomain 𝔤.c.relOpen.isScDomain (isScSmooth_principal_comp_r hf 𝔤.isChart) 𝔤.smooth_g fun u hu => mem_U_of_mem_O 𝔤.c.isRetraction (hO u hu)
  refine h2.congr (relOpen_univ 𝔤.isOpen).isScDomain fun u hu => ?_
  exact congrArg (𝔤.c.principal f) (r_eq_self 𝔤.c.isRetraction (hO u hu))

/-- The values `n_y(u) t(u)` of an sc-smooth family of vectors. -/
theorem smooth_nY_comp (y : Y) {t : 𝔤.V 0 → 𝔤.c.F 0} (ht : IsScSmooth (E := 𝔤.V) (F := 𝔤.c.F) 𝔤.U t) : IsScSmooth (E := 𝔤.V) (F := G y) 𝔤.U fun u => 𝔤.nY y u (t u) :=
  IsScSmooth.comp (f := scPair (E := 𝔤.V) (F := 𝔤.V) (G := 𝔤.c.F) id t) (relOpen_univ 𝔤.isOpen).isScDomain ((relOpen_univ 𝔤.isOpen).prod_univ 𝔤.c.F).isScDomain (𝔤.smooth_nY y)
    ((isScSmooth_id (relOpen_univ 𝔤.isOpen).isScDomain).scPair (relOpen_univ 𝔤.isOpen).isScDomain ht) fun _ hu => ⟨hu, mem_univ _⟩

/-- **The derivative of the values on the trivial cylinders.** Near `0` the section `f` along the germ has the same values `n_y(u)` as an sc-smooth family `c₀(u)` with `c₀(0) = 0`. Then `D(n_y f)(0) = n_y(0) Dc₀(0)`. -/
theorem dY_eq_of_split (hf : A.B.IsScSmoothSection f) (y : Y) {c₀ : 𝔤.V 0 → 𝔤.c.F 0} (hc : IsScSmooth (E := 𝔤.V) (F := 𝔤.c.F) 𝔤.U c₀) (h0 : c₀ 0 = 0) (he : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤.nY y u (𝔤.c.principal f (𝔤.g u)) = 𝔤.nY y u (c₀ u)) (v : 𝔤.V 0) :
    𝔤.dY f y v = 𝔤.nY y 0 (scDeriv (E := 𝔤.V) (F := 𝔤.c.F) 𝔤.U c₀ 0 v) := by
  have k := scDeriv_linear_comp 𝔤.isOpen 𝔤.zero_mem (𝔤.smooth_nY y) hc h0
  rw [← k.2 v]
  obtain ⟨U', h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 (he.and (𝔤.isOpen.mem_nhds 𝔤.zero_mem))
  have s1 := 𝔤.smooth_nY_comp y (𝔤.smooth_section hf)
  have s2 := k.1
  have hz : (0 : 𝔤.V 1) ∈ 𝔤.V.lvlSet U' 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h3
  have hs : U' ⊆ 𝔤.U := fun u hu => (h1 u hu).2
  have h4 := scDeriv_eq_of_eqOn_relOpen (relOpen_univ h2) s1.isSc1 s2.isSc1 hs hs (fun u hu => (h1 u hu).1) hz
  exact congrArg (fun T : 𝔤.V 0 →L[ℝ] (G y) 0 => T v) h4

end VarGerm

namespace PartGerm

variable {f : A.Obj → A.W} (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)

/-- **The value of a related operator on a variation which is constant on the parts.** Let the section `f` along the germ have the values of `c₀(u)` on the trivial cylinders, with `c₀(0) = 0`, and let the restrictions of `Dc₀(0) v` to the parts be `0`. Then `S (Dg(0) v) = Dc₀(0) v`. -/
theorem apply_dg_of_split (hf : A.B.IsScSmoothSection f) {c₀ : 𝔤.V 0 → 𝔤.c.F 0} (hc : IsScSmooth (E := 𝔤.V) (F := 𝔤.c.F) 𝔤.U c₀) (h0 : c₀ 0 = 0) (he : ∀ y, ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤.nY y u (𝔤.c.principal f (𝔤.g u)) = 𝔤.nY y u (c₀ u))
    {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} {Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} {v : 𝔤.V 0} (h1 : (ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b) (S (𝔤.dg hx v)) = ContinuousLinearMap.piMap Sb ((ContinuousLinearMap.pi fun b => 𝔤.dgb hxb b) v))
    (h2 : (ContinuousLinearMap.pi fun y => 𝔤.val hx y) (S (𝔤.dg hx v)) = (LinearMap.pi fun y => (𝔤.dY f y : 𝔤.V 0 →ₗ[ℝ] (G y) 0)) v) (hv : (ContinuousLinearMap.pi fun b => 𝔤.dgb hxb b) v = 0)
    {k : ↥(𝔤.point hx).K} (hk : (k : (𝔤.point hx).c.F 0) = scDeriv (E := 𝔤.V) (F := 𝔤.c.F) 𝔤.U c₀ 0 v) (hkb : (ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b) k = 0) : S (𝔤.dg hx v) = k := by
  refine sub_eq_zero.1 (𝔤.res_val_injective hx hxb _ ?_ ?_)
  · rw [map_sub, h1, hv, map_zero, hkb, sub_zero]
  · rw [map_sub, h2]
    refine sub_eq_zero.2 (funext fun y => ?_)
    change 𝔤.dY f y v = 𝔤.nY y 0 (k : (𝔤.point hx).c.F 0)
    rw [hk]
    exact 𝔤.dY_eq_of_split hf y hc h0 (he y) v

end PartGerm

end SBLocalization

end Polyfold
