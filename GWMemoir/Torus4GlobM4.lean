import GWMemoir.Torus4GlobM3

/-!
# The splicing isomorphism at the node of `twoSpheres`, `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.49: the
total gluing `(⊕_a, ⊖_a)` is an isomorphism, pp. 45–50), at the constant map from two spheres
joined at a node, on an atlas with the standard neck charts and the shifts `s₀ⱼ = 1`, for
`0 < |a| < 1/2`.

The core `K_a` is the set of `v ∈ H^{3,δ₀}_c` with `π_a v = v` (`SaK`, equivalently
`⊖_a v = 0` on the node pair).  The glued map of `v`, read on the sphere through `Φ_a`, is
`nodeSec_G β a η` for the representative `η` of `v` (`⊕_a η = q + nodeSec_G ∘ Φ_a`,
`nodeSec_glued_eq`), and `H³(S_a)` is read as the maps `S² → E` locally `H³` at every point.

* **`t4m_G_hloc`**: `⊕_a` lands in `H³(S_a)`;
* **`t4m_splice_inj`**: `⊕_a` is injective on `K_a` (from `saU_eta_eq`);
* **`t4mBlk_spec`**: the inverse `G ↦ t4mBlk G` lands in `K_a` and `⊕_a (t4mBlk G) = G`;
* **`t4m_splice_iso`**: for every `G ∈ H³(S_a)` there is exactly one `v ∈ K_a` with
  `⊕_a v = G`, and every `v ∈ K_a` glues to an element of `H³(S_a)`;
* `t4mBlk_add`, `t4mBlk_smul`: the inverse `G ↦ t4mBlk G` is linear.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
  (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)

include hβ ha0 ha in
/-- **`⊕_a` lands in `H³(S_a)`**: the glued map of a section of class `(3, δ)`, read on the
sphere, is locally `H³` at every point. -/
theorem t4m_G_hloc {η : twoSpheres.S → E} {d : ℝ} (hη : SobInvSec 3 d η) (y : S2) :
    SobInvHloc 3 (nodeSec_G β a η) y := by
  by_cases hn : y = -pt 2
  · subst hn
    have hs : -pt 2 ∈ (holChart 1 (by norm_num)).source :=
      nodeSa_sig_symm_zero ▸ sobInv_sig_symm_mem 0
    refine (sobInvHloc_iff_hol 1 (by norm_num) hs _).2 ?_
    have e : holChart 1 (by norm_num) (-pt 2) = 0 := nodeSa_sig_neg_pt2
    rw [e]
    exact sobInv_G_sig hβ ha0 ha hη 0
  · exact (sobInvHloc_iff_hol (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hn) _).2
      (sobInv_G_chi hβ ha0 ha hη _)

include hβ ha0 ha hA h1 in
/-- **`⊕_a` is injective on the core `K_a`.** -/
theorem t4m_splice_inj {v v' : (blocks A δ h0 hmono) 0} (hK : SaK A δ h0 hmono hβ a v)
    (hK' : SaK A δ h0 hmono hβ a v') {η η' : Section E twoSpheres} (hc : Continuous η)
    (hc' : Continuous η') (hm : IsMatchingSection twoSpheres η)
    (hm' : IsMatchingSection twoSpheres η') (hr : IsRep η v) (hr' : IsRep η' v')
    (hG : nodeSec_G β a η = nodeSec_G β a η') : v = v' := by
  have he : nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a η =
      nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a η' := by
    funext z
    rw [nodeSec_glued_eq hβ ha0 ha, nodeSec_glued_eq hβ ha0 ha, hG]
  have hη := saU_eta_eq hβ hA h1 ha0 ha hK hK' hc hc' hm hm' hr hr' he
  subst hη
  exact saGood_isRep_unique hr hr'

variable (Gm : S2 → E) (hGm : ∀ y, SobInvHloc 3 Gm y)

/-- **The inverse lands in the core and glues to `G`**: `t4mBlk G ∈ K_a`, with the continuous
matching representative `t4mEta G`, and `⊕_a (t4mEta G) = G`. -/
theorem t4mBlk_spec :
    t4mBlk δ h0 hmono hβ ha0 ha hGm hA h1 ∈ sectionSpace A δ h0 hmono ∧
      SaK A δ h0 hmono hβ a (t4mBlk δ h0 hmono hβ ha0 ha hGm hA h1) ∧
      Continuous (t4mEta β a Gm) ∧ IsMatchingSection twoSpheres (t4mEta β a Gm) ∧
      IsRep (t4mEta β a Gm) (t4mBlk δ h0 hmono hβ ha0 ha hGm hA h1) ∧
      nodeSec_G β a (t4mEta β a Gm) = Gm :=
  ⟨t4mBlk_mem hβ ha0 ha hGm hA h1, t4mBlk_saK hβ ha0 ha hGm hA h1,
    t4mEta_continuous hβ ha0 ha hGm, t4mEta_isMatching, t4mBlk_isRep hβ ha0 ha hGm hA h1,
    t4m_glue⟩

include hβ ha0 ha hA h1 hGm in
/-- **The splicing isomorphism `⊕_a : K_a → H³(S_a)`, `a ≠ 0`.**  For every map `G : S² → E`
locally `H³` at every point there is exactly one `v` of the core `K_a` (`v ∈ H^{3,δ₀}_c`,
`π_a v = v`) whose representative glues to `G`; and every `v ∈ K_a` has a representative of
class `(3, δ₀)` whose glued map is locally `H³` at every point. -/
theorem t4m_splice_iso :
    (∃! v : (blocks A δ h0 hmono) 0, v ∈ sectionSpace A δ h0 hmono ∧
      SaK A δ h0 hmono hβ a v ∧ ∃ η : Section E twoSpheres, Continuous η ∧
        IsMatchingSection twoSpheres η ∧ IsRep η v ∧ nodeSec_G β a η = Gm) ∧
    ∀ v ∈ sectionSpace A δ h0 hmono, SaK A δ h0 hmono hβ a v →
      ∃ η : Section E twoSpheres, IsContSection (fun _ => q) η ∧
        IsMatchingSection twoSpheres η ∧ IsRep η v ∧ SobInvSec 3 (δ 0) η ∧
        ∀ y, SobInvHloc 3 (nodeSec_G β a η) y := by
  obtain ⟨hmem, hK, hc, hm, hr, hg⟩ := t4mBlk_spec hβ ha0 ha hA h1 Gm hGm
  refine ⟨⟨_, ⟨hmem, hK, _, hc, hm, hr, hg⟩, ?_⟩, ?_⟩
  · rintro v' ⟨-, hK', η', hc', hm', hr', hg'⟩
    exact (t4m_splice_inj hβ ha0 ha hA h1 hK hK' hc hc' hm hm' hr hr' (hg.trans hg'.symm)).symm
  · intro v hv _
    obtain ⟨η, hcs, hm, hr, hs⟩ := saGood_of_mem A δ h0 hmono hA hv
    exact ⟨η, hcs, hm, hr, hs, t4m_G_hloc hβ ha0 ha hs⟩

/-! ## The inverse is linear -/

include hβ ha0 ha hA h1 in
lemma t4m_inv_eq {Gm : S2 → E} (hGm : ∀ y, SobInvHloc 3 Gm y) {v : (blocks A δ h0 hmono) 0}
    (hK : SaK A δ h0 hmono hβ a v) {η : Section E twoSpheres} (hc : Continuous η)
    (hm : IsMatchingSection twoSpheres η) (hr : IsRep η v) (hg : nodeSec_G β a η = Gm) :
    t4mBlk δ h0 hmono hβ ha0 ha hGm hA h1 = v := by
  obtain ⟨-, hK', hc', hm', hr', hg'⟩ := t4mBlk_spec hβ ha0 ha hA h1 Gm hGm
  exact t4m_splice_inj hβ ha0 ha hA h1 hK' hK hc' hc hm' hm hr' hr (hg'.trans hg.symm)

lemma t4m_G_add (η η' : twoSpheres.S → E) :
    nodeSec_G β a (η + η') = nodeSec_G β a η + nodeSec_G β a η' := by
  funext y
  change _ = nodeSec_G β a η y + nodeSec_G β a η' y
  rw [nodeSec_G, nodeSec_G, nodeSec_G]
  split_ifs
  · rfl
  · rfl
  · change _ • (η _ + η' _) + _ • (η _ + η' _) = _
    rw [smul_add, smul_add]; abel

lemma t4m_G_smul (r : ℝ) (η : twoSpheres.S → E) :
    nodeSec_G β a (r • η) = r • nodeSec_G β a η := by
  funext y
  change _ = r • nodeSec_G β a η y
  rw [nodeSec_G, nodeSec_G]
  split_ifs
  · rfl
  · rfl
  · change _ • (r • η _) + _ • (r • η _) = _
    rw [smul_add, smul_comm _ r, smul_comm (1 - _) r]

include ha0 ha in
lemma t4m_saK_add {v v' : (blocks A δ h0 hmono) 0} (hK : SaK A δ h0 hmono hβ a v)
    (hK' : SaK A δ h0 hmono hβ a v') : SaK A δ h0 hmono hβ a (v + v') := by
  intro k
  have e := hK k
  have e' := hK' k
  rw [piSc_of_mem hβ ⟨ha0, ha⟩] at e e' ⊢
  rw [map_add, map_add, e, e']

include ha0 ha in
lemma t4m_saK_smul (r : ℝ) {v : (blocks A δ h0 hmono) 0} (hK : SaK A δ h0 hmono hβ a v) :
    SaK A δ h0 hmono hβ a (r • v) := by
  intro k
  have e := hK k
  rw [piSc_of_mem hβ ⟨ha0, ha⟩] at e ⊢
  rw [map_smul, map_smul, e]

lemma t4m_isMatching_add {η η' : Section E twoSpheres} (hm : IsMatchingSection twoSpheres η)
    (hm' : IsMatchingSection twoSpheres η') : IsMatchingSection twoSpheres (η + η') :=
  fun x y h => by simp only [Pi.add_apply, hm x y h, hm' x y h]

lemma t4m_isMatching_smul (r : ℝ) {η : Section E twoSpheres}
    (hm : IsMatchingSection twoSpheres η) : IsMatchingSection twoSpheres (r • η) :=
  fun x y h => by simp only [Pi.smul_apply, hm x y h]

/-- **The inverse is additive.** -/
theorem t4mBlk_add {G G' : S2 → E} (hG : ∀ y, SobInvHloc 3 G y)
    (hG' : ∀ y, SobInvHloc 3 G' y) (hGG : ∀ y, SobInvHloc 3 (G + G') y) :
    t4mBlk δ h0 hmono hβ ha0 ha hGG hA h1 =
      t4mBlk δ h0 hmono hβ ha0 ha hG hA h1 + t4mBlk δ h0 hmono hβ ha0 ha hG' hA h1 := by
  obtain ⟨-, hK, hc, hm, hr, hg⟩ := t4mBlk_spec hβ ha0 ha hA h1 G hG
  obtain ⟨-, hK', hc', hm', hr', hg'⟩ := t4mBlk_spec hβ ha0 ha hA h1 G' hG'
  exact t4m_inv_eq hβ ha0 ha hA h1 hGG (t4m_saK_add hβ ha0 ha hK hK') (hc.add hc')
    (t4m_isMatching_add hm hm') (hr.add hr') (by rw [t4m_G_add, hg, hg'])

/-- **The inverse is homogeneous.** -/
theorem t4mBlk_smul (r : ℝ) {G : S2 → E} (hG : ∀ y, SobInvHloc 3 G y)
    (hrG : ∀ y, SobInvHloc 3 (r • G) y) :
    t4mBlk δ h0 hmono hβ ha0 ha hrG hA h1 = r • t4mBlk δ h0 hmono hβ ha0 ha hG hA h1 := by
  obtain ⟨-, hK, hc, hm, hr, hg⟩ := t4mBlk_spec hβ ha0 ha hA h1 G hG
  exact t4m_inv_eq hβ ha0 ha hA h1 hrG (t4m_saK_smul hβ ha0 ha r hK) (hc.const_smul r)
    (t4m_isMatching_smul r hm) (hr.smul r) (by rw [t4m_G_smul, hg])

end GWMemoir
