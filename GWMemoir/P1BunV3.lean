import GWMemoir.P1BunV2

/-!
# The fibre maps from a glued point to the forms along sections near the identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (pp. 14–15), §2.4
(Theorem 2.50, pp. 49–52) and Proposition 3.39 (p. 98).

A gluing through one node with data `(a_v, Θ_v, η_u)` and centre `M_c` is read through a fixed
holomorphic `χ` and a fixed `M_p`: `T_u(y) = M_p⁻¹ M_c G_u(Θ_v y)`, and
`ex(z, ξ_u z) = T_u(χ⁻¹ z)` where `T_u(y)` lies in the hemisphere of `χ(y)`.

* `p1bvgXi χ T`: the section `ξ` with `ex(z, ξ z) = T(χ⁻¹ z)`;
* **`p1bvg_base`**: `P1BvtBase` for `Θ_v ∘ χ⁻¹`, `N = M_p⁻¹ M_c` and this section;
* **`p1bvg_core`**: near `u₀` the fibre maps `NA ∘ dn` and `up ∘ NB` of the gluing, with target the
  forms along `ξ_u` in the blocks of an atlas adapted to `T_{u₀} ∘ χ⁻¹`, are given by ambient maps
  which are sc-smooth in all variables on `[0]` and on `[1]`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-- The section `ξ` along the identity with `ex(z, ξ z) = T(χ⁻¹ z)`. -/
def p1bvgXi (χ : S2D) (T : S2 → S2) : Section E2 sphere3 := p1g6Eta ncMU fun z => T (χ.symm z)

lemma p1bvgXi_ex {χ : S2D} {T : S2 → S2} (hh : ∀ y, T y ∈ ncM_hemi (χ y)) (z : S2) :
    ncM_localAddition.ex ⟨ncMU z, p1bvgXi χ T z⟩ = T (χ.symm z) :=
  p1g6_ex_eta (u := ncMU) (w := fun z => T (χ.symm z)) (fun z => by
    have h := hh (χ.symm z)
    rw [χ.apply_symm_apply] at h
    exact h) z

lemma p1bvgXi_cont {χ : S2D} {T : S2 → S2} (hT : Continuous T) (hh : ∀ y, T y ∈ ncM_hemi (χ y)) :
    IsContSection ncMU (p1bvgXi χ T) :=
  p1g6_isContSection (u := ncMU) (w := fun z => T (χ.symm z)) contMDiff_ncMU.continuous
    (hT.comp χ.symm.continuous) fun z => by
      have h := hh (χ.symm z)
      rw [χ.apply_symm_apply] at h
      exact h

/-- The inverse of a map which intertwines `J₁`, `J₂` intertwines `J₂`, `J₁`. -/
lemma p1bvg_inv_comm {A B J₁ J₂ : E2 →L[ℝ] E2} (h : A.comp J₁ = J₂.comp A)
    (h1 : A.comp B = ContinuousLinearMap.id ℝ E2) (h2 : B.comp A = ContinuousLinearMap.id ℝ E2) :
    B.comp J₂ = J₁.comp B := by
  have e : B.comp ((A.comp J₁).comp B) = B.comp ((J₂.comp A).comp B) := by rw [h]
  have e1 : B.comp ((A.comp J₁).comp B) = (B.comp A).comp (J₁.comp B) := rfl
  have e2 : B.comp ((J₂.comp A).comp B) = (B.comp J₂).comp (A.comp B) := rfl
  rw [e1, e2, h1, h2, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at e
  exact e.symm

/-- `χ⁻¹` is holomorphic when `χ` is. -/
lemma P1BvgHol.symm {χ : S2D} (h : P1BvgHol χ) : P1BvgHol χ.symm := fun y => by
  set x := χ.symm y with hx
  have hxy : χ x = y := χ.apply_symm_apply y
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ (χ.symm y) :=
    (χ.contMDiff _).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ.symm (χ x) :=
    (χ.symm.contMDiff _).mdifferentiableAt (by simp)
  have hd1' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ x := hd1
  have hd2' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ.symm y := by rw [← hxy]; exact hd2
  have e1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ x).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ.symm y) =
      ContinuousLinearMap.id ℝ E2 := by
    have h := mfderiv_comp y hd1 hd2'
    rw [show (χ : S2 → S2) ∘ χ.symm = id from funext χ.apply_symm_apply, mfderiv_id] at h
    exact h.symm
  have e2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ.symm y).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ x) =
      ContinuousLinearMap.id ℝ E2 := by
    have h := mfderiv_comp x hd2 hd1'
    rw [show (χ.symm : S2 → S2) ∘ χ = id from funext χ.symm_apply_apply, mfderiv_id, hxy] at h
    exact h.symm
  have h' := h x
  rw [hxy] at h'
  exact p1bvg_inv_comm h' e1 e2

/-- **The base data of a gluing read through `χ` and `M_p`.** -/
theorem p1bvg_base {χ : S2D} (hχ : P1BvgHol χ) {c p : p1Conf3} {a : ℂ} {Θ : S2D}
    {η : Section E2 twoSpheres} (ha : a ∈ t4kΛ) (hΘ : P1BvgHol Θ) {T : S2 → S2}
    (hT : ∀ y, T y = p1Mob (p1bvgConf c p) (p1bu1G a η (Θ y)))
    (hh : ∀ y, T y ∈ ncM_hemi (χ y)) :
    P1BvtBase a (χ.symm.trans Θ) η (p1bu1Aut c p) (p1bvgXi χ T) where
  ha := ha
  hU := p1bu1_hU η
  hS y := p1bvg_isUnit_transport _ _
  hol := p1bv_holo_trans hχ.symm hΘ
  hex y := by
    rw [p1bvgXi_ex hh, hT, p1bvgConf_mob]
    rfl

section Core

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {d : ℕ} {m₀ : ℕ} {X : NodalSurface m₀} {Y : ScBanach} {Rp : Form E2 X → Y 0 → Prop}
  {An : Form E2 X → Prop}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- **The fibre maps of a gluing near `u₀`**, read on the forms along the sections `ξ_u`,
`ex(z, ξ_u z) = T_u(χ⁻¹ z)`. -/
theorem p1bvg_core {χ : S2D} (hχ : P1BvgHol χ) (c p : p1Conf3)
    {A' : SectionAtlas (E := E2) sphere3 ncMU} (hA' : DiscsInCharts A') (GS : GlueData A')
    -- the parameters
    {πa : (Fin d → ℝ) → ℂ} {πΘ : (Fin d → ℝ) → S2D} {α : V → ℂ} {Θ : V → S2D}
    {dn : V → Form E2 X → Form E2 twoSpheres} {up : V → Form E2 twoSpheres → Form E2 X}
    {u₀ : (parDom V W) 0} {G S : Set ((parDom V W) 0)} (hG : IsOpen G) (hu₀ : u₀ ∈ G)
    (hu₀S : u₀ ∈ S)
    {l : (parDom V W) 0 → (Fin d → ℝ)}
    (hls : IsScSmooth (E := parDom V W) (F := ScBanach.const (Fin d → ℝ)) G l)
    (hl₀ : l u₀ ≠ 0) (hla : ∀ u ∈ G, u ∈ S → πa (l u) = α u.1)
    (hlΘ : ∀ u ∈ G, u ∈ S → πΘ (l u) = Θ u.1)
    (hsa : ∀ᶠ l' in 𝓝 (l u₀), πa l' ∈ t4kΛ ∧ ∀ y : S2,
      ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : (Fin d → ℝ) × S2 => πΘ q.1 q.2) (l', y))
    -- the glued maps
    {η : (parDom V W) 0 → Section E2 twoSpheres} {T : (parDom V W) 0 → S2 → S2}
    (haΛ : ∀ u ∈ G, u ∈ S → α u.1 ∈ t4kΛ) (hΘh : ∀ u ∈ G, u ∈ S → P1BvgHol (Θ u.1))
    (hT : ∀ u ∈ G, u ∈ S → ∀ y, T u y = p1Mob (p1bvgConf c p) (p1bu1G (α u.1) (η u) (Θ u.1 y)))
    (hTc : ∀ u ∈ G, u ∈ S → Continuous (T u)) (hh : ∀ u ∈ G, u ∈ S → ∀ y, T u y ∈ ncM_hemi (χ y))
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt (χ : S2 → S2) As)
    {F : (parDom V W) 0 → (blocks (reAtlasD (χ : S2 → S2) As hDu) δs h0s hmonos) 0}
    (hF : IsScSmooth (E := parDom V W) (F := blocks (reAtlasD (χ : S2 → S2) As hDu) δs h0s hmonos)
      G F)
    (hr : ∀ u ∈ G, u ∈ S → IsRep (A := reAtlasD (χ : S2 → S2) As hDu) (p1g6Eta χ (T u)) (F u))
    (hw : ∀ i, ∀ q ∈ KP, T u₀ (χ.symm ((extChartAt 𝓘(ℝ, E2) (A'.center i)).symm
        (sphere3.place (A'.center i) (A'.ε i) q))) ∈ (extChartAt 𝓘(ℝ, E2) (A'.center i)).source)
    -- the operators
    (O : P1BvgOps (As := A') δs h0s hmonos Y Rp An α Θ dn up u₀.1)
    (hup : ∀ v F F', up v (F + F') = up v F + up v F')
    (hadd : ∀ F F' x x', Rp F x → Rp F' x' → Rp (F + F') (x + x'))
    (hdn : ∀ v ∈ O.B, ∀ F, An F → α v ∈ t4kΛ →
      IsAntiOff jStd sphTree2.X ntCentre2.fold (dn v F : Form E2 sphTree2.X)) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧
      ∃ (A : (parDom V W) 0 → Y 0 →L[ℝ] (s2FibSc jStd hA' δs h0s hmonos) 0)
        (Bm : (parDom V W) 0 → (s2FibSc jStd hA' δs h0s hmonos) 0 →L[ℝ] Y 0),
      P1BvFib G' A ∧ P1BvFib G' Bm ∧ ∀ u ∈ G', u ∈ S →
        ∀ H : P1BvtBase (α u.1) (χ.symm.trans (Θ u.1)) (η u) (p1bu1Aut c p) (p1bvgXi χ (T u)),
          (∀ F w, An F → Rp F w →
            IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos) (p1bvtNA H (dn u.1 F))
              (A u w).1) ∧
          (∀ (ϖ : Form E2 sphere3) (w : (s2FibSc jStd hA' δs h0s hmonos) 0),
            IsAntiOff jStd sphere3 ncMU ϖ →
            IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 →
            Rp (up u.1 (p1bvtNB H ϖ)) (Bm u w)) := by
  obtain ⟨Sg, hSg⟩ := p1bvg_exists_secOp χ hDu A' δs h0s hmonos
  obtain ⟨O', hOB⟩ := O.pre χ hχ
  have hdG : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  let π : P1BvtPar d := ⟨πa, fun l' => χ.symm.trans (πΘ l'), fun _ => p1bu1Aut c p⟩
  have hm2 : IsScSmooth (E := parDom V W) (F := blocks A' δs h0s hmonos) G fun u => Sg 0 (F u) :=
    IsScSmooth.comp hdG (isScDomain_univ _) (Sg.isScSmooth (isScDomain_univ _)) hF
      (mapsTo_univ _ _)
  have hm := hls.scPair hdG hm2
  have hrep : ∀ u ∈ G, u ∈ S → IsRep (A := A') (p1bvgXi χ (T u)) (Sg 0 (F u)) := fun u hu hS =>
    hSg _ _ (hr u hu hS)
  have hsm : ∀ᶠ l' in 𝓝 (l u₀), π.SmAt l' := by
    filter_upwards [hsa] with l' hl'
    refine ⟨hl'.1, fun y => ?_, fun w => ?_, fun w => ?_⟩
    · have h1 : ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) ∞
          (fun q : (Fin d → ℝ) × S2 => (q.1, χ.symm q.2)) (l', y) :=
        contMDiffAt_fst.prodMk ((χ.symm.contMDiff.comp contMDiff_snd).contMDiffAt)
      exact ContMDiffAt.comp (g := fun q : (Fin d → ℝ) × S2 => πΘ q.1 q.2) (l', y)
        (hl'.2 (χ.symm y)) h1
    · exact ((p1bu1Aut c p).smooth_φ.comp contMDiff_snd).contMDiffAt
    · exact ((p1bu1Aut c p).smooth_ψ.comp contMDiff_snd).contMDiffAt
  have H₀ : P1BvtBase (π.a (l u₀)) (π.Θ (l u₀)) (η u₀) (π.N (l u₀)) (p1bvgXi χ (T u₀)) := by
    have h := p1bvg_base hχ (haΛ u₀ hu₀ hu₀S) (hΘh u₀ hu₀ hu₀S) (hT u₀ hu₀ hu₀S) (hh u₀ hu₀ hu₀S)
    rw [← hla u₀ hu₀ hu₀S, ← hlΘ u₀ hu₀ hu₀S] at h
    exact h
  obtain ⟨G', h1, h2, h3, A, Bm, h4, h5, h6⟩ := p1bvg_local hA' δs h0s hmonos π Y Rp An GS hG hu₀
    hm (p1bvgXi_cont (hTc u₀ hu₀ hu₀S) (hh u₀ hu₀ hu₀S)) (hrep u₀ hu₀ hu₀S) hl₀ hsm O' hup hadd
    (fun v hv => hdn v (hOB ▸ hv)) H₀
    (p1bvg_good (fun y => p1bvgXi_ex (hh u₀ hu₀ hu₀S) y) hw)
  refine ⟨G', h1, h2, h3, A, Bm, h4, h5, fun u hu hS H => ?_⟩
  exact h6 u hu _ _ _ (hla u (h3 hu) hS)
    (congrArg (fun Θ' : S2D => χ.symm.trans Θ') (hlΘ u (h3 hu) hS))
    rfl (p1bvgXi_cont (hTc u (h3 hu) hS) (hh u (h3 hu) hS)) (hrep u (h3 hu) hS) H

end Core

end GWMemoir
