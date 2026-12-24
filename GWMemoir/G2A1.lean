import GWMemoir.SaNlAllProp
import GWMemoir.NTPatchAbs

/-!
# Propositions 4.7, 4.23, 4.25 for a linear family re-centred at a smooth point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118), 4.25 (p. 121) and 4.8 (p. 104).

Let `T_a : E → F`, `|a| < r`, be a family of sc-Fredholm operators of index `d` with
`f(a, h) = T_a h` sc-smooth and with the compactness property (`PFam ℂ E F r`).  At a smooth point
`e = (e₁, e₂)` and on any open `U` with `U + e ⊆ {|a| < r}`, the map
`g(v) = f(v + e) = T_{v₁ + e₁}(v₂ + e₂)` satisfies the propositions, with `A = ℂ × 0`, `H = 0 × E`.
This is the statement of `GWMemoir.Torus4NodeFibProps` for any such family; `U` need not be a disc.

* `g2a_levelDeriv`: along `H`, `D_m g(x)(0, k) = T_{x₁ + e₁} k`.
* **`g2a_prop_4_7`**, **`g2a_prop_4_23`**, **`g2a_prop_4_25`**.
* `g2a_deriv_one`, **`g2a_index`**: the linearizations are sc-Fredholm of index `d + 2`.
* **`g2a_split`**: an sc-splitting `B ⊕ X` with `B ⊇ A` finite-dimensional, `X ⊆ H` and
  `ker Dg(0) ⊆ B`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold

section Centred

variable {E F : ScBanach} {r : ℝ} (M : PFam ℂ E F r)

local notation "EE" => linFamDom E
local notation "FG" => linFamMap (PFam.T M)
local notation "GF" => PFam.T M
local notation "GU" => linFamU E r
local notation "AA" => linFamA E
local notation "HH" => linFamH E

/-- `(a, h) ↦ T_a h` is sc-smooth on `{|a| < r}`. -/
lemma g2a_lin_smooth : IsScSmooth (linFamU E r) (linFamMap M.T) := M.hTs

variable {d : ℤ} (hd : ∀ a : ℂ, ‖a‖ < r → scIndex (M.T a) = d)
variable {e : (linFamDom E) 0} (he : e ∈ (linFamDom E).smooth)
  {U : Set ((linFamDom E) 0)} (hUo : IsOpen U)
  (hmaps : MapsTo (fun v => v + e) U (linFamU E r))

include he hUo hmaps in
/-- `g(v) = T_{v₁ + e₁}(v₂ + e₂)` is sc-smooth on `U`. -/
theorem g2a_isScSmooth : IsScSmooth U fun v => FG (v + e) :=
  IsScSmooth.comp (relOpen_of_isOpen hUo).isScDomain isScDomain_linFamU
    (g2a_lin_smooth M)
    (isScSmooth_add_const he (relOpen_of_isOpen hUo).isScDomain) hmaps

include he hUo hmaps in
/-- **The level derivatives of `g` along `H`**: `D_m g(x)(0, k) = T_{x₁ + a₀} k` (`e'` a lift of
`e` to level `m + 1`). -/
theorem g2a_levelDeriv {m : ℕ} {x : EE (m + 1)} (hx : x ∈ (EE).lvlSet U (m + 1))
    {e' : EE (m + 1)} (he' : (EE).toBase (m + 1) e' = e) (k : E m) :
    levelDeriv (scDeriv U fun v => FG (v + e)) m x ((0 : ℂ), k) = GF (x.1 + e.1) m k := by
  rw [levelDeriv_comp_add_const hUo isOpen_linFamU
    (g2a_lin_smooth M).isSc1 he hmaps hx he']
  have hx' : x + e' ∈ (EE).lvlSet GU (m + 1) := by
    rw [ScBanach.mem_lvlSet, map_add, he']
    exact hmaps ((EE).mem_lvlSet.1 hx)
  have hL : levelDeriv (scDeriv GU (FG)) m (x + e') ((0 : ℂ), k) = GF (x + e').1 m k :=
    levelDeriv_linFam_snd (g2a_lin_smooth M) hx' k
  rw [hL]
  have h1 : e'.1 = e.1 := by rw [← he', linFamDom_toBase]
  rw [Prod.fst_add, h1]

include he hUo hmaps in
/-- **Memoir Proposition 4.25 for `g(v) = T_{v₁ + e₁}(v₂ + e₂)`**, `A = ℂ × 0`, `H = 0 × E`:
along `H`, `D_m g(a)` is `T_{a₁ + a₀}`, which does not depend on the `H` part of `a`. -/
theorem g2a_prop_4_25 : Prop_4_25 U (fun v => FG (v + e)) AA HH := by
  intro m lam hlam
  obtain ⟨e', he'⟩ := (EE).mem_smooth_iff.1 he (m + 1)
  refine ⟨1, one_pos, fun a _ _ haU η hη _ haηU h hh => ?_⟩
  have hη1 : η.1 = 0 := fst_eq_zero_of_mem_H hη
  have e1 := g2a_levelDeriv M he hUo hmaps haU he' h.2
  have e2 := g2a_levelDeriv M he hUo hmaps haηU he' h.2
  rw [← eq_of_mem_H hh] at e1 e2
  rw [e1, e2, Prod.fst_add, hη1, add_zero, sub_self, norm_zero]
  exact mul_nonneg hlam.le (norm_nonneg _)

include he hUo hmaps in
/-- **Memoir Proposition 4.7 for `g(v) = T_{v₁ + e₁}(v₂ + e₂)`**: `g` is sc-smooth and regularizing. -/
theorem g2a_prop_4_7 : Prop_4_7 U fun v => FG (v + e) := by
  refine ⟨g2a_isScSmooth M he hUo hmaps, fun m x hx hfx => ?_⟩
  obtain ⟨em, hem⟩ := (EE).mem_smooth_iff.1 he m
  obtain ⟨em1, hem1⟩ := (EE).mem_smooth_iff.1 he (m + 1)
  have hxe : x + em ∈ (EE).lvlSet GU m := by
    rw [ScBanach.mem_lvlSet, map_add, hem]
    exact hmaps ((EE).mem_lvlSet.1 hx)
  obtain ⟨w, hw⟩ := (prop_4_7_linFam (g2a_lin_smooth M) M.hT).2 m
    (x + em) hxe (by rw [map_add, hem]; exact hfx)
  refine ⟨w - em1, ?_⟩
  rw [map_sub, hw, hem1, map_add, hem, add_sub_cancel_right]

include hd he hUo hmaps in
/-- At every smooth point `x ∈ U` on level `1`, `Dg(x) = Df(x + e)` is sc-Fredholm of index
`d + 2`. -/
theorem g2a_deriv_one (x : EE 1) (hx : x ∈ (EE).lvlSet U 1) (hs : x ∈ (EE).smoothLvl 1) :
    IsScFredholm (derivOpAt (g2a_prop_4_7 M he hUo hmaps).1
      hx hs) ∧
    scIndex (derivOpAt (g2a_prop_4_7 M he hUo hmaps).1
      hx hs) = d + 2 := by
  have hf := g2a_lin_smooth M
  obtain ⟨e₁, he₁⟩ := (EE).mem_smooth_iff.1 he 1
  have hx' : x + e₁ ∈ (EE).lvlSet GU 1 := by
    rw [ScBanach.mem_lvlSet, map_add, he₁]
    exact hmaps ((EE).mem_lvlSet.1 hx)
  have hs' : x + e₁ ∈ (EE).smoothLvl 1 := by
    change (EE).toBase 1 (x + e₁) ∈ ((EE).smooth : Set _)
    rw [map_add, he₁]
    exact add_mem hs he
  have hD : derivOpAt (g2a_prop_4_7 M he hUo hmaps).1 hx hs =
      derivOpAt hf hx' hs' :=
    isScOperator_toScOperator_congr _ _
      (scDeriv_comp_add_const hUo isOpen_linFamU hf.isSc1 he hmaps hx he₁)
  rw [hD]
  have h := isScFredholm_derivOpAt_linFam hf hx' hs' (M.hT _ (mem_lvlSet_linFamU.1 hx'))
  rwa [hd _ (mem_lvlSet_linFamU.1 hx')] at h

include hd he hUo hmaps in
/-- **Memoir Proposition 4.23 for `g(v) = T_{v₁ + e₁}(v₂ + e₂)`**, `A = ℂ × 0`, `H = 0 × E`:
(1) at smooth points `Dg(x) = Df(x + e)` is sc-Fredholm of index `d + 2`;
(2) `η ↦ g(a + η)` is `C¹` on every level (it is affine); (3) the compactness of `D₂ f`
along `A ⊕ (K + ℝ(0, η₀))`. -/
theorem g2a_prop_4_23 :
    Prop_4_23 U (fun v => FG (v + e)) AA HH
      (g2a_prop_4_7 M he hUo hmaps).1 := by
  have hf := g2a_lin_smooth M
  have hone := g2a_deriv_one M hd he hUo hmaps
  refine ⟨⟨fun x hx hs => (hone x hx hs).1, fun x hx hs x' hx' hs' => by
    rw [(hone x hx hs).2, (hone x' hx' hs').2]⟩, fun m => ?_, ?_⟩
  · -- (2)
    obtain ⟨em, hem⟩ := (EE).mem_smooth_iff.1 he m
    refine ⟨1, one_pos, fun a _ _ => ?_⟩
    have h2 : (E).toBase m em.2 = e.2 := by rw [← hem, linFamDom_toBase]
    have hlev : ∀ p : EE m, levelMap (fun v => FG (v + e)) m p =
        GF (p.1 + e.1) m (p.2 + em.2) := fun p => by
      apply levelMap_eq_of_toBase_eq
      have hq : (EE).toBase m p + e = (p.1 + e.1, (E).toBase m (p.2 + em.2)) := by
        rw [linFamDom_toBase, map_add, h2]
        rfl
      rw [(GF (p.1 + e.1)).toBase_comm]
      change _ = FG ((EE).toBase m p + e)
      rw [hq]
      rfl
    have hη1 : ∀ η : (EE).levelSub HH m, (η : EE m).1 = 0 := fun η => fst_eq_zero_of_mem_H η.2
    have hfun : (fun η : (EE).levelSub HH m => levelMap (fun v => FG (v + e)) m
        (a + (η : EE m))) = fun η : (EE).levelSub HH m =>
          GF (a.1 + e.1) m (a.2 + (η : EE m).2 + em.2) := funext fun η => by
      have h1 : (a + (η : EE m)).1 = a.1 := by rw [Prod.fst_add, hη1 η, add_zero]
      have h2' : (a + (η : EE m)).2 = a.2 + (η : EE m).2 := Prod.snd_add _ _
      rw [hlev, h1, h2']
    rw [hfun]
    refine ContDiff.contDiffOn ?_
    have hs : ContDiff ℝ ∞ fun η : (EE).levelSub HH m => a.2 + (η : EE m).2 + em.2 :=
      (contDiff_const.add (contDiff_snd.comp
        ((EE).levelSub HH m).subtypeL.contDiff)).add contDiff_const
    exact ((GF (a.1 + e.1) m).contDiff.comp hs).of_le (by simp)
  · -- (3)
    intro K hKfin hKH hKs m p p₀ h y z hp hp₀ hpt hh hhb hD hy hz
    obtain ⟨e', he'⟩ := (EE).mem_smooth_iff.1 he (m + 1)
    set w : EE 0 := ((0 : ℂ), e.2) with hwdef
    have hw : w ∈ HH := Submodule.mem_prod.2 ⟨Submodule.zero_mem _, Submodule.mem_top⟩
    have hws : w ∈ (EE).smooth := by
      have hwe : w = e - (e.1, 0) := by
        refine Prod.ext ?_ ?_ <;> simp [hwdef]
      rw [hwe]
      exact sub_mem he (mem_smooth_fst e.1)
    have hea : ((e.1, 0) : EE 0) ∈ AA :=
      Submodule.mem_prod.2 ⟨Submodule.mem_top, Submodule.zero_mem _⟩
    have hK'H : K ⊔ Submodule.span ℝ {w} ≤ HH :=
      sup_le hKH (by rw [Submodule.span_le, singleton_subset_iff]; exact hw)
    have hK's : K ⊔ Submodule.span ℝ {w} ≤ (EE).smooth :=
      sup_le hKs (by rw [Submodule.span_le, singleton_subset_iff]; exact hws)
    have hK'f : FiniteDimensional ℝ (K ⊔ Submodule.span ℝ {w} : Submodule ℝ (EE 0)) := by
      have := hKfin
      infer_instance
    have heK : e ∈ AA ⊔ (K ⊔ Submodule.span ℝ {w}) := by
      have hsum : e = (e.1, 0) + w := by
        refine Prod.ext ?_ ?_ <;> simp [hwdef]
      rw [hsum]
      exact add_mem (Submodule.mem_sup_left hea)
        (Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span rfl)))
    refine (prop_4_23_linFam (g2a_lin_smooth M) M.hT hd M.hTc).2.2
      (K ⊔ Submodule.span ℝ {w}) hK'f hK'H hK's m (fun j => p j + e') (p₀ + (EE).incl m e') h y z
      (fun j => ⟨?_, ?_⟩) ?_ ?_ hh hhb (fun j => ?_) hy hz
    · rw [map_add, he']
      have hle : AA ⊔ K ≤ AA ⊔ (K ⊔ Submodule.span ℝ {w}) := sup_le_sup_left le_sup_left _
      exact add_mem (hle (hp j).1) heK
    · rw [ScBanach.mem_lvlSet, map_add, he']
      exact hmaps ((EE).mem_lvlSet.1 (hp j).2)
    · rw [map_add, show (EE).toBase m ((EE).incl m e') = (EE).toBase (m + 1) e' from rfl, he']
      exact hmaps hp₀
    · simp only [map_add]
      exact hpt.add_const _
    · rw [← levelDeriv_comp_add_const hUo isOpen_linFamU hf.isSc1 he hmaps (hp j).2 he']
      exact hD j

variable (h0U : (0 : (linFamDom E) 0) ∈ U)

include hd he hUo hmaps h0U in
/-- **`Dg(0)` is Fredholm of index `d + 2`**. -/
theorem g2a_index :
    (scDeriv U (fun v => FG (v + e)) 0).IsFredholm ∧
      fredholmIndex (scDeriv U (fun v => FG (v + e)) 0) = d + 2 := by
  have h01 : (0 : EE 1) ∈ (EE).lvlSet U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0U
  have hs01 : (0 : EE 1) ∈ (EE).smoothLvl 1 := by
    change (EE).toBase 1 0 ∈ ((EE).smooth : Set _)
    rw [map_zero]; exact zero_mem _
  obtain ⟨h1, h2⟩ := g2a_deriv_one M hd he hUo hmaps 0 h01 hs01
  rw [scIndex_eq_fredholmIndex, derivOpAt_zero] at h2
  have h3 := (isScFredholm_iff.1 h1).1
  rw [derivOpAt_zero] at h3
  exact ⟨h3, h2⟩

include hd he hUo hmaps h0U in
/-- **The splitting of Proposition 4.8 for `g`**: `B = ℂ × V`, `V` the image of `ker Dg(0)` in
`E` (finite-dimensional and smooth), and `X = 0 × X'`, `X'` an sc-complement of `V`
(Proposition 1.1.7 of the book). -/
theorem g2a_split :
    ∃ B' X' : Submodule ℝ (EE 0), (EE).IsScSplitting B' X' ∧ FiniteDimensional ℝ B' ∧
      AA ≤ B' ∧ X' ≤ HH ∧
      LinearMap.ker (scDeriv U (fun v => FG (v + e)) 0 : EE 0 →ₗ[ℝ] F 0) ≤ B' := by
  have h01 : (0 : EE 1) ∈ (EE).lvlSet U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0U
  have hs01 : (0 : EE 1) ∈ (EE).smoothLvl 1 := by
    change (EE).toBase 1 0 ∈ ((EE).smooth : Set _)
    rw [map_zero]; exact zero_mem _
  obtain ⟨s⟩ := (g2a_deriv_one M hd he hUo hmaps 0 h01 hs01).1
  have := s.finite_K
  have hker0 : LinearMap.ker (scDeriv U (fun v => FG (v + e)) 0 : EE 0 →ₗ[ℝ] F 0) = s.K := by
    rw [s.ker_eq, derivOpAt_zero]
  set V : Submodule ℝ (E 0) := s.K.map (LinearMap.snd ℝ ℂ (E 0)) with hVdef
  have hVs : V ≤ (E).smooth := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' := (EE).mem_smooth_iff.1 (s.K_le_smooth hq)
    refine (E).mem_smooth_iff.2 fun m => ?_
    obtain ⟨y, hy⟩ := hq' m
    refine ⟨y.2, ?_⟩
    rw [← hy, linFamDom_toBase]
    rfl
  obtain ⟨X, hX⟩ := (E).proposition_1_1_7 V hVs
  have hB : FiniteDimensional ℝ ((⊤ : Submodule ℝ ℂ).prod V) := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun p => (p.1.1, (⟨p.1.2, p.2.2⟩ : V)), map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : (⊤ : Submodule ℝ ℂ).prod V →ₗ[ℝ] ℂ × V)
      fun p q h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => (x.2 : E 0)) h
    exact Subtype.ext (Prod.ext h1 h2)
  have hBX : (EE).IsScSplitting ((⊤ : Submodule ℝ ℂ).prod V) ((⊥ : Submodule ℝ ℂ).prod X) :=
    IsScSplitting.prod (ScBanach.const ℂ).isScSplitting_bot_top.symm hX
  refine ⟨_, _, hBX, hB, Submodule.prod_mono le_rfl bot_le, Submodule.prod_mono le_rfl le_top,
    fun q hq => ?_⟩
  rw [hker0] at hq
  exact ⟨Submodule.mem_top, ⟨q, hq, rfl⟩⟩

end Centred

end GWMemoir
