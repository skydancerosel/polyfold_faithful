import GWMemoir.P1Hg2

/-!
# The charts at a twisted triple point: isomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12.  For a chart
with the conditions `P1hgOK`:

* `p1hg_iso0_main`, `p1hg_isoSa_main`: an isomorphism of two domains is on the main sphere a Möbius
  map `m` with `m(e₂) = e₂`; over `a ≠ 0` it carries `χ⁻¹(c/l)`, `χ⁻¹(c/(lκ))` to those of the other
  domain.
* `p1hg_slice0`, `p1hg_sliceSa`: it fixes both slice points: the centre is almost preserved, so `m`
  moves `e₀` and `e₁` by at most `ε` (`sep0`, `sep`), and there the value determines the point
(`sig`). * **`p1hg_iso`**: an isomorphism of two objects forces equal moduli, equal gluing
  parameters and equal maps; `p1hg_iso_zero`, `p1hg_iso_ne`: it is the identity of the domain;
* **`p1hg_inj`**: isomorphic objects have the same parameter; `p1hg_iso_eq`: there is at most one
  isomorphism; `p1hg_aut`: the isotropy is trivial.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. Isomorphisms of the domains -/

section Dom

variable {l k k' : ℂ} {hl : P1TripLam l k} {hl' : P1TripLam l k'}

/-- The main sphere is a component of the nodal domain. -/
lemma p1hg_par_main (hl : P1TripLam l k) :
    P1soPar (p1TripDom0F l k hl) (Sum.inl (pt 0) : S22) fun z => (Sum.inl z : S22) :=
  p1soG_par (k := 1) (ψ := (NodalSurface.Iso.refl (p1TripDom0F l k hl)).φ)
    (NodalSurface.Iso.refl (p1TripDom0F l k hl)).holo 0

/-- **An isomorphism of two nodal domains is a Möbius map on the main sphere**, which fixes `e₂`. -/
theorem p1hg_iso0_main (f : (p1TripDom0F l k hl).Iso (p1TripDom0F l k' hl')) :
    ∃ m : HolAutS2, (∀ z : S2, f.φ (Sum.inl z : S22) = (Sum.inl (m.φ z) : S22)) ∧
      m.φ (pt 2) = pt 2 := by
  have hneg : f.φ (Sum.inr (-pt 2) : S22) = (Sum.inr (-pt 2) : S22) := f.marked 1
  have hneg' : f.symm.φ (Sum.inr (-pt 2) : S22) = (Sum.inr (-pt 2) : S22) := by
    have e : f.symm.φ (f.φ (Sum.inr (-pt 2) : S22)) = (Sum.inr (-pt 2) : S22) :=
      NodalSurface.Iso.symm_apply_apply f _
    rwa [hneg] at e
  obtain ⟨q, hq⟩ : ∃ q : S2, f.φ (Sum.inl (pt 0) : S22) = (Sum.inl q : S22) := by
    rcases hfp : (f.φ (Sum.inl (pt 0) : S22) : S22) with q | q
    · exact ⟨q, rfl⟩
    · exfalso
      obtain ⟨y, hy⟩ := p1td_mapsTo_inr (g := f.symm.φ) f.symm.φ.continuous hneg' q
      have e : f.symm.φ (f.φ (Sum.inl (pt 0) : S22)) = (Sum.inl (pt 0) : S22) :=
        NodalSurface.Iso.symm_apply_apply f _
      rw [hfp] at e
      rw [hy] at e
      exact Sum.inr_ne_inl e
  have h1 := p1hc_par_iso f (p1hg_par_main hl)
  obtain ⟨m, hm⟩ := p1hc_par_unique h1 (p1hg_par_main hl')
    ((congrArg (p1soK (p1TripDom0F l k' hl')) hq).trans (p1soK_eq'.2 (p1hf_inl_comp q (pt 0))))
  have hm' : ∀ z : S2, f.φ (Sum.inl z : S22) = (Sum.inl (m.φ z) : S22) := hm
  refine ⟨m, hm', ?_⟩
  have h2 : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ (p1TripDom0F l k hl).nodes := rfl
  have h3 := Set.mem_image_of_mem (Sym2.map f.φ) h2
  have h4 : (Sym2.map f.φ) '' (p1TripDom0F l k hl).nodes = (p1TripDom0F l k' hl').nodes := f.nodes
  rw [h4] at h3
  have h5 : Sym2.map f.φ s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) =
      s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := h3
  have h6 : f.φ (Sum.inl (pt 2) : S22) ∈ s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := by
    rw [← h5]; exact Sym2.mem_mk_left _ _
  rw [hm'] at h6
  rcases Sym2.mem_iff.1 h6 with h7 | h7
  · exact Sum.inl_injective h7
  · exact absurd h7 (by simp)

variable {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}

/-- The marked points of the glued domain before the Möbius normalization. -/
lemma p1hg_mobInv_marked (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hl : P1TripLam l k) :
    nodeSa_mobInv (nodeSa_c a) ((p1TripDomSaF a l k ha0 ha hl).marked 0) =
        nodeU_chart.symm (nodeSa_c a / l) ∧
      nodeSa_mobInv (nodeSa_c a) ((p1TripDomSaF a l k ha0 ha hl).marked 1) = pt 2 ∧
      nodeSa_mobInv (nodeSa_c a) ((p1TripDomSaF a l k ha0 ha hl).marked 2) =
        nodeU_chart.symm (nodeSa_c a / (l * k)) := by
  have h0 := p1tco_lam_ne_zero hl
  refine ⟨p1ng_mobInv_eq ha0 ha ?_, p1ng_mobInv_eq ha0 ha ?_, p1ng_mobInv_eq ha0 ha ?_⟩
  · rw [← p1td_Phi_ghost a h0 (p1TripMarked_core hl 2)]; rfl
  · rw [← p1td_Phi_neg a (p1TripMarked_core hl 3)]; rfl
  · rw [← p1td_Phi_ghost a (mul_ne_zero h0 hl.1) (p1TripMarked_core hl 4)]; rfl

/-- An isomorphism of two glued domains as an automorphism of the sphere. -/
def p1hgHolOfSa (f : (p1TripDomSaF a l k ha0 ha hl).Iso (p1TripDomSaF a' l k' ha0' ha' hl')) :
    HolAutS2 where
  φ := f.φ
  ψ := f.φ.symm
  smooth_φ := f.φ.contMDiff
  smooth_ψ := f.φ.symm.contMDiff
  left := f.φ.symm_apply_apply
  right := f.φ.apply_symm_apply
  holo y v := (congrArg (fun L => L v) (f.holo y)).symm

/-- **An isomorphism of two glued domains is a Möbius map before the normalizations**: it fixes `e₂`
and carries the marked points `χ⁻¹(c/l)`, `χ⁻¹(c/(lκ))` to those of the second domain. -/
theorem p1hg_isoSa_main
    (f : (p1TripDomSaF a l k ha0 ha hl).Iso (p1TripDomSaF a' l k' ha0' ha' hl')) :
    ∃ m : HolAutS2, (∀ z : S2, nodeSa_mobInv (nodeSa_c a') (f.φ z) =
        m.φ (nodeSa_mobInv (nodeSa_c a) z)) ∧ m.φ (pt 2) = pt 2 ∧
      m.φ (nodeU_chart.symm (nodeSa_c a / l)) = nodeU_chart.symm (nodeSa_c a' / l) ∧
      m.φ (nodeU_chart.symm (nodeSa_c a / (l * k))) =
        nodeU_chart.symm (nodeSa_c a' / (l * k')) := by
  let m : HolAutS2 := p1MAutComp (p1pqMinv ha0 ha).symm
    (p1MAutComp (p1hgHolOfSa f) (p1pqMinv ha0' ha'))
  have hm : ∀ z : S2, nodeSa_mobInv (nodeSa_c a') (f.φ z) =
      m.φ (nodeSa_mobInv (nodeSa_c a) z) := fun z => by
    change _ = (p1pqMinv ha0' ha').φ (f.φ ((p1pqMinv ha0 ha).ψ (nodeSa_mobInv (nodeSa_c a) z)))
    rw [← p1pqMinv_φ ha0 ha, (p1pqMinv ha0 ha).left]
    exact (p1pqMinv_φ ha0' ha' _).symm
  have hk : ∀ i, m.φ (nodeSa_mobInv (nodeSa_c a) ((p1TripDomSaF a l k ha0 ha hl).marked i)) =
      nodeSa_mobInv (nodeSa_c a') ((p1TripDomSaF a' l k' ha0' ha' hl').marked i) := fun i =>
    (hm _).symm.trans (congrArg (nodeSa_mobInv (nodeSa_c a')) (f.marked i))
  obtain ⟨p0, p1, p2⟩ := p1hg_mobInv_marked ha0 ha hl
  obtain ⟨q0, q1, q2⟩ := p1hg_mobInv_marked ha0' ha' hl'
  exact ⟨m, hm, ((congrArg m.φ p1).symm.trans (hk 1)).trans q1,
    ((congrArg m.φ p0).symm.trans (hk 0)).trans q0, ((congrArg m.φ p2).symm.trans (hk 2)).trans q2⟩

/-- **An isomorphism of two nodal domains which fixes `e₀`, `e₁` on the main sphere** exists only
for `κ = κ'` and is the identity. -/
theorem p1hg_iso0_id (f : (p1TripDom0F l k hl).Iso (p1TripDom0F l k' hl'))
    (f0 : f.φ (Sum.inl (pt 0) : S22) = (Sum.inl (pt 0) : S22))
    (f1 : f.φ (Sum.inl (pt 1) : S22) = (Sum.inl (pt 1) : S22)) :
    k = k' ∧ ∀ z : S22, f.φ z = z := by
  let g : (p1TripDom0 l k hl).Iso (p1TripDom0 l k' hl') :=
    { φ := f.φ
      holo := f.holo
      marked := fun i => by
        fin_cases i
        · exact f0
        · exact f1
        · exact f.marked 0
        · exact f.marked 1
        · exact f.marked 2
      nodes := f.nodes }
  exact p1TripDom0_iso_eq g

/-- **An isomorphism of two glued domains which fixes `e₀`, `-e₂`** exists only for `a = a'`, `κ =
κ'` and is the identity. -/
theorem p1hg_isoSa_id
    (f : (p1TripDomSaF a l k ha0 ha hl).Iso (p1TripDomSaF a' l k' ha0' ha' hl'))
    (f0 : f.φ (pt 0 : S2) = (pt 0 : S2)) (f1 : f.φ (-pt 2 : S2) = (-pt 2 : S2)) :
    a = a' ∧ k = k' ∧ ∀ z : S2, f.φ z = z := by
  let g : (p1TripDomSa a l k ha0 ha hl).Iso (p1TripDomSa a' l k' ha0' ha' hl') :=
    { φ := f.φ
      holo := f.holo
      marked := fun i => by
        have key : ∀ {i : Fin 5} {q : S2}, (p1TripDomSa a l k ha0 ha hl).marked i = q →
            (p1TripDomSa a' l k' ha0' ha' hl').marked i = q → f.φ q = q →
            f.φ ((p1TripDomSa a l k ha0 ha hl).marked i) =
              (p1TripDomSa a' l k' ha0' ha' hl').marked i := fun {i q} e e' hq => by
          rw [e']
          exact (congrArg f.φ e).trans hq
        fin_cases i
        · exact key (p1TripDomSa_marked_zero ha0 ha hl) (p1TripDomSa_marked_zero ha0' ha' hl') f0
        · exact key (p1TripDomSa_marked_one ha0 ha hl) (p1TripDomSa_marked_one ha0' ha' hl') f1
        · exact f.marked 0
        · exact f.marked 1
        · exact f.marked 2
      nodes := f.nodes }
  exact p1TripDomSa_iso_eq g

/-- A nodal domain and a glued domain are not isomorphic. -/
theorem p1hg_not_iso (f : (p1TripDom0F l k hl).Iso (p1TripDomSaF a l k' ha0 ha hl')) : False := by
  have h2 : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ (p1TripDom0F l k hl).nodes := rfl
  have e : Sym2.map f.φ '' (p1TripDom0F l k hl).nodes = ∅ := f.nodes
  exact (Set.notMem_empty _ (e ▸ Set.mem_image_of_mem _ h2)).elim

end Dom

/-! ## 2. The slice points are fixed -/

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {D : P1hgDat} {κ e ε : ℝ} (h : P1hgRad hA δ h0 hmono hD D κ e ε)

local notation "ηη" => p1NEta hA δ h0 hmono hD

include h in
/-- The maps over `a = 0` are `κ`-close to the centre. -/
lemma p1hg_map0_close {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r) (y : twoSpheres.S) :
    dist (p1hfMap0 D.A (ηη x) y) (p1hfV D.A y) < κ := h.mod y _ _ (h.clo0 x hx y)

include h in
/-- **The slice points are fixed over `a = 0`**: a Möbius map with `m(e₂) = e₂` and
`W'(m(z)) = W(z)` for the two maps of the chart fixes `e₀` and `e₁`. -/
theorem p1hg_slice0 {x x' : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r) (hx' : ‖x'‖ < D.r)
    (hz : ∀ q, P1hgSl q → ηη x (Sum.inl q) = 0) (hz' : ∀ q, P1hgSl q → ηη x' (Sum.inl q) = 0)
    (m : HolAutS2) (hm2 : m.φ (pt 2) = pt 2)
    (hc : ∀ z : S2, p1hfMap0 D.A (ηη x') (Sum.inl (m.φ z)) = p1hfMap0 D.A (ηη x) (Sum.inl z)) :
    ∀ q, P1hgSl q → m.φ q = q := by
  have hle : dist (m.φ (pt 0)) (pt 0) ≤ ε ∧ dist (m.φ (pt 1)) (pt 1) ≤ ε := by
    by_contra hlt
    rw [not_and_or, not_le, not_le] at hlt
    obtain ⟨z, hd⟩ := h.sep0 m hm2 hlt
    have e1 := p1hg_map0_close h hx' (Sum.inl (m.φ z))
    have e2 := p1hg_map0_close h hx (Sum.inl z)
    rw [hc z] at e1
    have e4 := dist_triangle_left (p1hfV D.A (Sum.inl (m.φ z))) (p1hfV D.A (Sum.inl z))
      (p1hfMap0 D.A (ηη x) (Sum.inl z))
    linarith
  intro q hq
  refine h.sig q hq x' hx' (hz' q hq) _ ?_ ((hc q).trans (p1hg_map0_zero D.A (hz q hq)))
  rcases hq with rfl | rfl
  · exact hle.1
  · exact hle.2

include h in
/-- **The slice points are fixed over `a ≠ 0`**: a Möbius map which carries the marked points of one
glued sphere to those of another and satisfies `W'(m(y)) = W(y)` for the two glued maps fixes `e₀`
and `e₁`. -/
theorem p1hg_sliceSa {β : ℝ → ℝ} (hβ : IsCutoff β) {x x' : (p1NEuSc hA δ h0 hmono hD) 0}
    (hx : ‖x‖ < D.r) (hx' : ‖x'‖ < D.r) (hz : ∀ q, P1hgSl q → ηη x (Sum.inl q) = 0)
    (hz' : ∀ q, P1hgSl q → ηη x' (Sum.inl q) = 0) {a a' : ℂ} (ha0 : a ≠ 0) (has : ‖a‖ < D.s)
    (ha0' : a' ≠ 0) (has' : ‖a'‖ < D.s) {k k' : ℂ} (hk : k ∈ ball D.κ₀ D.t)
    (hk' : k' ∈ ball D.κ₀ D.t) (m : HolAutS2) (hm2 : m.φ (pt 2) = pt 2)
    (m1 : m.φ (nodeU_chart.symm (nodeSa_c a / D.l)) = nodeU_chart.symm (nodeSa_c a' / D.l))
    (m2 : m.φ (nodeU_chart.symm (nodeSa_c a / (D.l * k))) =
      nodeU_chart.symm (nodeSa_c a' / (D.l * k')))
    (hc : ∀ y : S2, p1hfGl D.A β a' (p1NPre p1NLoc (ηη x')) (m.φ y) =
      p1hfGl D.A β a (p1NPre p1NLoc (ηη x)) y) :
    ∀ q, P1hgSl q → m.φ q = q := by
  have hle : dist (m.φ (pt 0)) (pt 0) ≤ ε ∧ dist (m.φ (pt 1)) (pt 1) ≤ ε := by
    by_contra hlt
    rw [not_and_or, not_le, not_le] at hlt
    obtain ⟨z, hd⟩ := h.sep a a' ha0 has ha0' has' k hk k' hk' m hm2 m1 m2 hlt
    have e1 := p1hg_gl_U h hβ hx' ha0' has' (m.φ z)
    have e2 := p1hg_gl_U h hβ hx ha0 has z
    rw [hc z] at e1
    have e4 := dist_triangle_left (p1hgU D.A a' (m.φ z)) (p1hgU D.A a z)
      (p1hfGl D.A β a (p1NPre p1NLoc (ηη x)) z)
    linarith
  intro q hq
  have hq' : dist (m.φ q) q ≤ ε := by
    rcases hq with rfl | rfl
    · exact hle.1
    · exact hle.2
  refine h.sig q hq x' hx' (hz' q hq) _ hq' ?_
  exact (p1hg_far_main h hβ ha0' has' _ (h.far q hq _ hq')).symm.trans ((hc q).trans
    ((p1hg_far_main h hβ ha0 has _ (h.far q hq q (by rw [dist_self]; exact h.εpos))).trans
      (p1hg_map0_zero D.A (hz q hq))))

/-! ## 3. Isomorphisms of the objects -/

section Obj

variable {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hO : P1hgOK hA δ h0 hmono hD D)
  (p p' : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D)

include h in
lemma p1hg_iso_zero {hl : P1TripLam D.l p.κ} {hl' : P1TripLam D.l p'.κ}
    (φ : (p1TripDom0F D.l p.κ hl).Iso (p1TripDom0F D.l p'.κ hl'))
    (hc : ∀ z : S22, p1hfMap0 D.A (ηη p'.x.1.2) (φ.φ z) = p1hfMap0 D.A (ηη p.x.1.2) z) :
    p.κ = p'.κ ∧ ∀ z : S22, φ.φ z = z := by
  obtain ⟨m, hm, m2⟩ := p1hg_iso0_main φ
  have hs := p1hg_slice0 h (p1hg_norm_lt p) (p1hg_norm_lt p') (fun q hq => p1hgPar_eta p hq)
    (fun q hq => p1hgPar_eta p' hq) m m2 fun z =>
      (congrArg (p1hfMap0 D.A (ηη p'.x.1.2)) (hm z)).symm.trans (hc (Sum.inl z))
  exact p1hg_iso0_id φ ((hm (pt 0)).trans (congrArg _ (hs _ (Or.inl rfl))))
    ((hm (pt 1)).trans (congrArg _ (hs _ (Or.inr rfl))))

include h in
lemma p1hg_iso_ne (ha0 : p.x.1.1 ≠ 0) (ha0' : p'.x.1.1 ≠ 0) {hl : P1TripLam D.l p.κ}
    {hl' : P1TripLam D.l p'.κ}
    (φ : (p1TripDomSaF p.x.1.1 D.l p.κ ha0 (p1hg_a_half p) hl).Iso
      (p1TripDomSaF p'.x.1.1 D.l p'.κ ha0' (p1hg_a_half p') hl'))
    (hc : ∀ z : S2, p1hfMapSa D.A β p'.x.1.1 (ηη p'.x.1.2) (φ.φ z) =
      p1hfMapSa D.A β p.x.1.1 (ηη p.x.1.2) z) :
    p.x.1.1 = p'.x.1.1 ∧ p.κ = p'.κ ∧ ∀ z : S2, φ.φ z = z := by
  have ha := p1hg_a_half p
  have ha' := p1hg_a_half p'
  obtain ⟨m, hm, m2, m3, m4⟩ := p1hg_isoSa_main φ
  have hG' : ∀ y : S2, p1hfGl D.A β p'.x.1.1 (p1NPre p1NLoc (ηη p'.x.1.2)) (m.φ y) =
      p1hfGl D.A β p.x.1.1 (p1NPre p1NLoc (ηη p.x.1.2)) y := fun y => by
    have h1 := hc (nodeSa_mob (nodeSa_c p.x.1.1) y)
    have h2 := hm (nodeSa_mob (nodeSa_c p.x.1.1) y)
    have h3 := nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) y
    have h4 := congrArg (p1hfGl D.A β p'.x.1.1 (p1NPre p1NLoc (ηη p'.x.1.2)))
      (h2.trans (congrArg m.φ h3))
    exact h4.symm.trans (h1.trans
      (congrArg (p1hfGl D.A β p.x.1.1 (p1NPre p1NLoc (ηη p.x.1.2))) h3))
  have hs := p1hg_sliceSa h hβ (p1hg_norm_lt p) (p1hg_norm_lt p') (fun q hq => p1hgPar_eta p hq)
    (fun q hq => p1hgPar_eta p' hq) ha0 p.lt ha0' p'.lt p.mem p'.mem m m2 m3 m4 hG'
  have hback : ∀ {z q w : S2}, nodeSa_mobInv (nodeSa_c p.x.1.1) z = q → m.φ q = q →
      nodeSa_mob (nodeSa_c p'.x.1.1) q = w → φ.φ z = w := fun {z q w} e1 e2 e3 => by
    have h2 := hm z
    rw [e1, e2] at h2
    exact ((nodeSa_mob_mobInv (nodeSa_c_ne_one ha0' ha') (nodeSa_c_ne_I ha0' ha') _).symm.trans
      (congrArg (nodeSa_mob (nodeSa_c p'.x.1.1)) h2)).trans e3
  exact p1hg_isoSa_id φ
    (hback (p1hf_mobInv_marked ha0 ha).1 (hs _ (Or.inl rfl)) (nodeSa_Psi_marked ha0' ha' 0))
    (hback (p1hf_mobInv_marked ha0 ha).2.1 (hs _ (Or.inr rfl)) nodeSa_mob_pt1)

/-- **An isomorphism of two objects of the chart forces equal moduli, equal gluing parameters and
equal maps.** -/
theorem p1hg_iso (f : (p1hgObj hO p).Iso (p1hgObj hO p')) :
    p.κ = p'.κ ∧ p.x.1.1 = p'.x.1.1 ∧
      (p.x.1.1 = 0 → p1hfMap0 D.A (ηη p.x.1.2) = p1hfMap0 D.A (ηη p'.x.1.2)) ∧
      (p.x.1.1 ≠ 0 →
        p1hfMapSa D.A β p.x.1.1 (ηη p.x.1.2) = p1hfMapSa D.A β p.x.1.1 (ηη p'.x.1.2)) := by
  obtain ⟨κ, e, ε, h⟩ := id hO
  by_cases ha0 : p.x.1.1 = 0 <;> by_cases ha0' : p'.x.1.1 = 0
  · have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hgObj0 hO p → α' = p1hgObj0 hO p' →
        α.Iso α' → p.κ = p'.κ ∧ p1hfMap0 D.A (ηη p.x.1.2) = p1hfMap0 D.A (ηη p'.x.1.2) := by
      rintro _ _ rfl rfl f
      obtain ⟨h1, h2⟩ := p1hg_iso_zero h p p' (hl := p1hgOK_lam hO p) (hl' := p1hgOK_lam hO p')
        f.φ f.comm
      exact ⟨h1, funext fun z => (f.comm z).symm.trans
        (congrArg (p1hfMap0 D.A (ηη p'.x.1.2)) (h2 z))⟩
    obtain ⟨h1, h2⟩ := key _ _ (p1hgObj_of_zero hO p ha0) (p1hgObj_of_zero hO p' ha0') f
    exact ⟨h1, ha0.trans ha0'.symm, fun _ => h2, fun hne => absurd ha0 hne⟩
  · exfalso
    have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hgObj0 hO p → α' = p1hgObjSa hO p' ha0' →
        α.Iso α' → False := by
      rintro _ _ rfl rfl f
      exact p1hg_not_iso (hl := p1hgOK_lam hO p) (hl' := p1hgOK_lam hO p') (ha0 := ha0')
        (ha := p1hg_a_half p') f.φ
    exact key _ _ (p1hgObj_of_zero hO p ha0) (p1hgObj_of_ne hO p' ha0') f
  · exfalso
    have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hgObj0 hO p' → α' = p1hgObjSa hO p ha0 →
        α.Iso α' → False := by
      rintro _ _ rfl rfl f
      exact p1hg_not_iso (hl := p1hgOK_lam hO p') (hl' := p1hgOK_lam hO p) (ha0 := ha0)
        (ha := p1hg_a_half p) f.φ
    exact key _ _ (p1hgObj_of_zero hO p' ha0') (p1hgObj_of_ne hO p ha0) f.symm
  · have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hgObjSa hO p ha0 →
        α' = p1hgObjSa hO p' ha0' → α.Iso α' → p.x.1.1 = p'.x.1.1 ∧ p.κ = p'.κ ∧
          p1hfMapSa D.A β p.x.1.1 (ηη p.x.1.2) = p1hfMapSa D.A β p'.x.1.1 (ηη p'.x.1.2) := by
      rintro _ _ rfl rfl f
      obtain ⟨h1, h2, h3⟩ := p1hg_iso_ne h p p' ha0 ha0' (hl := p1hgOK_lam hO p)
        (hl' := p1hgOK_lam hO p') f.φ f.comm
      exact ⟨h1, h2, funext fun z => (f.comm z).symm.trans
        (congrArg (p1hfMapSa D.A β p'.x.1.1 (ηη p'.x.1.2)) (h3 z))⟩
    obtain ⟨haa, hk, hm⟩ := key _ _ (p1hgObj_of_ne hO p ha0) (p1hgObj_of_ne hO p' ha0') f
    exact ⟨hk, haa, fun h' => absurd h' ha0, fun _ => by rw [hm, haa]⟩

/-- **Every automorphism of an object is the identity**: the isotropy of the chart is trivial. -/
theorem p1hg_aut (g : (p1hgObj hO p).Iso (p1hgObj hO p)) : g = StableMap.Iso.refl _ := by
  obtain ⟨κ, e, ε, h⟩ := id hO
  by_cases ha0 : p.x.1.1 = 0
  · have key : ∀ α : StableMap omS2 3 3 (δ 0), α = p1hgObj0 hO p →
        ∀ g : α.Iso α, g = StableMap.Iso.refl _ := by
      rintro _ rfl g
      exact StableMap.Iso.ext fun z => (p1hg_iso_zero h p p (hl := p1hgOK_lam hO p)
        (hl' := p1hgOK_lam hO p) g.φ g.comm).2 z
    exact key _ (p1hgObj_of_zero hO p ha0) g
  · have key : ∀ α : StableMap omS2 3 3 (δ 0), α = p1hgObjSa hO p ha0 →
        ∀ g : α.Iso α, g = StableMap.Iso.refl _ := by
      rintro _ rfl g
      exact StableMap.Iso.ext fun z => (p1hg_iso_ne h p p ha0 ha0 (hl := p1hgOK_lam hO p)
        (hl' := p1hgOK_lam hO p) g.φ g.comm).2.2 z
    exact key _ (p1hgObj_of_ne hO p ha0) g

/-- **Isomorphic objects have the same parameter `(κ, a, η)`** (Proposition 3.12), for the standard
neck charts with shifts `s₀ⱼ = 1`. -/
theorem p1hg_inj (h1 : ∀ j, A.s0 j = 1) (f : (p1hgObj hO p).Iso (p1hgObj hO p')) : p = p' := by
  obtain ⟨κ, e, ε, h⟩ := id hO
  obtain ⟨hk, ha, hz, hne⟩ := p1hg_iso hO p p' f
  refine p1hgPar_ext hk (p1np_pt_eq p.x p'.x ha ?_)
  by_cases ha0 : p.x.1.1 = 0
  · exact funext fun y => p1np_pre_inj (p1Mob_injective _ (congrFun (hz ha0) y))
  · have hmem := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 p.x.2
    have hmem' := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 p'.x.2
    have hhalf := p1hg_a_half p
    obtain ⟨ζ, hN⟩ := (h.rad.glu p.x.1.2 (p1hg_norm_lt p)).neck
    obtain ⟨ζ', hN'⟩ := (h.rad.glu p'.x.1.2 (p1hg_norm_lt p')).neck
    have hK := p1np_saK (hσ := hσ) (hβ := hβ) ha0 hmem.1 p.x.1.2 hmem.2.1
    have hK' : SaK A δ h0 hmono hβ p.x.1.1 p'.x.1.2.1 := by
      rw [ha]
      exact p1np_saK (hσ := hσ) (hβ := hβ) (ha ▸ ha0) hmem'.1 p'.x.1.2 hmem'.2.1
    obtain ⟨hc, hm, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD p.x.1.2
    obtain ⟨hc', hm', hr', -⟩ := p1NEta_spec hA δ h0 hmono hD p'.x.1.2
    exact p1np_eta_eq_sa hA δ h0 hmono hβ h1 ha0 hhalf hK hK' hc hc' hm hm' hr hr' hN hN'
      (p1hf_gl_of_mapSa ha0 hhalf (hne ha0))

/-- **There is at most one isomorphism between two objects of the chart.** -/
theorem p1hg_iso_eq (h1 : ∀ j, A.s0 j = 1) (f g : (p1hgObj hO p).Iso (p1hgObj hO p')) : f = g := by
  obtain rfl := p1hg_inj hO p p' h1 f
  rw [p1hg_aut hO p f, p1hg_aut hO p g]

/-- **The chart is injective on isomorphism classes.** -/
theorem p1hg_par_iso_iff (h1 : ∀ j, A.s0 j = 1) :
    Nonempty ((p1hgObj hO p).Iso (p1hgObj hO p')) ↔ p = p' :=
  ⟨fun ⟨f⟩ => p1hg_inj hO p p' h1 f, fun e => e ▸ ⟨StableMap.Iso.refl _⟩⟩

end Obj

end GWMemoir
