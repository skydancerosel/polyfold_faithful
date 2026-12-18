import GWMemoir.P1CrSepN

/-!
# Two ghost-bubble charts of different strata at one centre have no isomorphic objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, Proposition 3.12
(p. 69) and Theorem 3.13 (p. 70: the transition sets), for the ghost-bubble charts `N_s`
(`p1npUnif … s`) of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  For `s ≠ s'` the main labels `m = p1NMain s` and
`m' = p1NMain s'` differ.  For two charts `N_s`, `N_{s'}` at one centre `c` (any `c`, in
particular with `d(c₀, c₂)` small, near the corners, where the evaluation does not separate
them, `GWMemoir.P1EvSep`) no object of `N_s` is isomorphic to an object of `N_{s'}`
(**`p1crs_N_N_isEmpty`**):

* over `a = 0` and `a' = 0`: with the third label `v`, the labels `m', v` lie on the ghost of
  `N_s` and not on one component of `N_{s'}`;
* over `a = 0` and `a' ≠ 0` (and symmetrically): `m, m'` lie on one component of the sphere
  `S_{a'}` and not of `N_s`;
* over `a ≠ 0` and `a' ≠ 0`: the stabilization point `σ = -e₂` of `N_s` has the value
  `c₁ = M_c(e₁)`, and on `N_{s'}` (same centre) this value is taken only at `σ`
  (`p1np_sigSa`), so the isomorphism maps `-e₂` to itself; the cross-ratio of the three labels
  and `σ` in the coordinate `w = χ/(χ - 2)` is in the region of `m` on `S_a` and of `m'` on `S_{a'}`
  (`p1crsKN_reg`).

For two centres `c ≠ c'` the last case needs the position of the point of `N_{s'}` with the
value `c₁`; this is not treated here.

## Main results

* **`p1crs_coreNN`**: the cross-ratio argument on the glued domains;
* **`p1crs_N_N_obj`**, **`p1crs_N_N_isEmpty`**, **`p1crs_N_N_localTrans`**: for `s ≠ s'` and one
  centre `c`, any radii and cut-offs;
* **`p1crs_N_N_witness`**: the atlas and radius of `p1np_exists_rad` at `c = p1Std`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-- **Two glued surfaces of `N_s`, `N_{s'}`, `s ≠ s'`, are not isomorphic by a map keeping
`σ = -e₂`**: the cross-ratio of the three labels and `σ`, in the coordinate `w`, is in the region
of `p1NMain s` on the first and of `p1NMain s'` on the second. -/
theorem p1crs_coreNN {s s' : Fin 3} (hss : s ≠ s') {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}
    (f : (p1NDomSa s a ha0 ha).Iso (p1NDomSa s' a' ha0' ha'))
    (hQ : (f.φ (-pt 2) : S2) = -pt 2) : False := by
  have hcle := p1crs_norm_c_le ha0 ha
  have hcle' := p1crs_norm_c_le ha0' ha'
  obtain ⟨hε, hε0⟩ := p1crs_norm_eps_le (nodeSa_c_ne_zero a) hcle
  obtain ⟨hε', hε0'⟩ := p1crs_norm_eps_le (nodeSa_c_ne_zero a') hcle'
  have hk : ‖nodeSa_kappa (nodeSa_c a)‖ < 2 := (p1crs_norm_kappa_le hcle).trans_lt (by norm_num)
  have hk' : ‖nodeSa_kappa (nodeSa_c a')‖ < 2 :=
    (p1crs_norm_kappa_le hcle').trans_lt (by norm_num)
  have hm : ∀ l : Fin 3,
      f.φ (p1crsTIso.φ.symm (nodeU_chart.symm (p1crsNPos (p1crsEps (nodeSa_c a)) (p1NLab s l)))) =
        p1crsTIso.φ.symm
          (nodeU_chart.symm (p1crsNPos (p1crsEps (nodeSa_c a')) (p1NLab s' l))) := fun l => by
    rw [p1crsTIso_symm a hk, p1crsTIso_symm a' hk']
    exact f.marked l
  have hσ : f.φ (p1crsTIso.φ.symm (nodeU_chart.symm 1)) =
      p1crsTIso.φ.symm (nodeU_chart.symm 1) := by
    have q1 : p1crsTIso.φ.symm (nodeU_chart.symm 1) = -pt 2 := p1crsTIso_symm a hk 1
    rw [q1]
    exact hQ
  obtain ⟨n01, n02, n12, n1⟩ := p1crsNPos_ne hε hε0 s
  obtain ⟨n01', n02', n12', n1'⟩ := p1crsNPos_ne hε' hε0' s'
  have hX := p1crs_cr_eq_conj p1crsTIso p1crsTIso (ψ := f.φ) f.holo n01 n02 n12 n1 n01' n02'
    n12' n1' (hm 0) (hm 1) (hm 2) hσ
  change p1crsKN s (p1crsEps (nodeSa_c a)) = p1crsKN s' (p1crsEps (nodeSa_c a')) at hX
  have r1 := p1crsKN_reg hε hε0 s
  have r2 := p1crsKN_reg hε' hε0' s'
  rw [hX] at r1
  exact p1crsReg_disjoint (p1es_main_ne hss) r1 r2

section NN

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β β' : ℝ → ℝ} (hβ : IsCutoff β)
  (hβ' : IsCutoff β') {c : p1Conf3} {r r' : ℝ}
  (h : P1NFRad hA δ h0 hmono hD c r) (h' : P1NFRad hA δ h0 hmono hD c r')
  (hS' : P1NPSig hA δ h0 hmono hD r')

include hS'

/-- **No object of `N_s` is isomorphic to an object of `N_{s'}`**, `s ≠ s'`, for two charts at one
centre `c` (with any radii and cut-offs; `N_{s'}` with the detection radius `P1NPSig`). -/
theorem p1crs_N_N_obj {s s' : Fin 3} (hss : s ≠ s')
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ' r')
    (f : (p1nfObj s h x).Iso (p1nfObj s' h' x')) : False := by
  have hm := p1es_main_ne hss
  by_cases ha : x.1.1 = 0
  · have eN := (p1nfObj_zero_dom_u s h x ha).1
    by_cases ha' : x'.1.1 = 0
    · have eN' := (p1nfObj_zero_dom_u s' h' x' ha').1
      have key : ∀ X Y : NodalSurface 3, X = p1NDom0 s → Y = p1NDom0 s' → X.Iso Y → False := by
        intro X Y eX eY g
        subst eX eY
        obtain ⟨v, hvm, hvm'⟩ := p1es_exists_third hm
        exact p1crs_N0_not_same s' hvm'
          (P1crsSame.iso g (p1crs_N0_same s (Ne.symm hm) hvm))
      exact key _ _ eN eN' f.φ
    · have ha'' := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ').1 x'.2).1
      have eN' := (p1nfObj_ne_dom_u s' h' x' ha').1
      have key : ∀ X Y : NodalSurface 3, X = p1NDom0 s → Y = p1NDomSa s' x'.1.1 ha' ha'' →
          X.Iso Y → False := by
        intro X Y eX eY g
        subst eX eY
        exact p1crs_N0_not_same s (Ne.symm hm)
          (P1crsSame.iso g.symm (p1crs_NSa_same s' _ ha' ha'' _ _))
      exact key _ _ eN eN' f.φ
  · have ha2 := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1
    have eN := (p1nfObj_ne_dom_u s h x ha).1
    by_cases ha' : x'.1.1 = 0
    · have eN' := (p1nfObj_zero_dom_u s' h' x' ha').1
      have key : ∀ X Y : NodalSurface 3, X = p1NDomSa s x.1.1 ha ha2 → Y = p1NDom0 s' →
          X.Iso Y → False := by
        intro X Y eX eY g
        subst eX eY
        exact p1crs_N0_not_same s' hm (P1crsSame.iso g (p1crs_NSa_same s _ ha ha2 _ _))
      exact key _ _ eN eN' f.φ
    · have ha'' := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ').1 x'.2).1
      have hw : p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) (-pt 2) = p1Pt c 1 :=
        (p1np_mapSa_sigma p1NLoc hβ c ha ha2 _).trans
          (p1NMap0_eta p1NLoc hA δ h0 hmono hD c x.1.2).1
      revert f
      rw [p1nfObj_of_ne s h x ha, p1nfObj_of_ne s' h' x' ha']
      intro f
      have hcomm := f.comm (-pt 2)
      exact p1crs_coreNN hss (ha0 := ha) (ha := ha2) (ha0' := ha') (ha' := ha'') f.φ
        (p1np_sigSa h' hS' x' ha' _ (hcomm.trans hw))

variable (h1 : ∀ j, A.s0 j = 1) (hS : P1NPSig hA δ h0 hmono hD r)

/-- **`N_s ∩ N_{s'} = ∅`**, `s ≠ s'`, for two charts at one centre `c`, on the uniformizers. -/
theorem p1crs_N_N_isEmpty {s s' : Fin 3} (hss : s ≠ s')
    (z : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).O)
    (z' : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ' s' h' hS' h1).O) :
    IsEmpty (StableMap.Iso ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1
      ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ' s' h' hS' h1).obj z').1) :=
  ⟨fun f => p1crs_N_N_obj hA δ h0 hmono hD hG hσ hδ0 hβ hβ' h h' hS' hss z.down z'.down f⟩

/-- **The local transition property for `(N_s, N_{s'})` and `(N_{s'}, N_s)`**, `s ≠ s'`, at one
centre, on every family `t4gCat Ob haut` containing the objects of both charts. -/
theorem p1crs_N_N_localTrans {s s' : Fin 3} (hss : s ≠ s') {ι : Type}
    {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hin : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
    (hin' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ' s' h' ⊆ ⋃ i, Ob i) :
    T4gLocalTrans Ob haut (t4gLiftU hin (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1))
        (t4gLiftU hin' (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ' s' h' hS' h1)) ∧
      T4gLocalTrans Ob haut (t4gLiftU hin' (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ' s' h' hS' h1))
        (t4gLiftU hin (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1)) :=
  p1es_localTrans_lift _ _ hin hin' fun z z' =>
    p1crs_N_N_isEmpty hA δ h0 hmono hD hG hσ hδ0 hβ hβ' h h' hS' h1 hS hss z z'

end NN

/-- **Witness**: the atlas, weights `nodeWeights` and radius of `p1np_exists_rad` at the centre
`p1Std` (as in `p1es_N_N_witness`, without the evaluation radius); for every two strata
`s ≠ s'` the charts `N_s`, `N_{s'}` have no isomorphic objects. -/
theorem p1crs_N_N_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (hσ : P1NSigDisc A) (h1 : ∀ j, A.s0 j = 1) (r : ℝ)
      (h : P1NFRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) p1Std r)
      (hS : P1NPSig hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) r),
        ∀ (s s' : Fin 3), s ≠ s' → ∀ z z',
          IsEmpty (StableMap.Iso
            ((p1npUnif hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) hG hσ
              nodeWeights_spec.1 Neck.isCutoff_stdCutoff s h hS h1).obj z).1
            ((p1npUnif hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) hG hσ
              nodeWeights_spec.1 Neck.isCutoff_stdCutoff s' h hS h1).obj z').1) := by
  obtain ⟨A, hA, hG, hσ, h1, hrad⟩ := p1np_exists_rad
  obtain ⟨r, h, hS⟩ := hrad p1Std
  exact ⟨A, hA, hG, hσ, h1, r, h, hS, fun s s' hss z z' =>
    p1crs_N_N_isEmpty hA _ _ _ _ hG hσ _ Neck.isCutoff_stdCutoff Neck.isCutoff_stdCutoff h h hS
      h1 hS hss z z'⟩

end GWMemoir
