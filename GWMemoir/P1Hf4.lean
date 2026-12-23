import GWMemoir.P1Hf3
import GWMemoir.P1Sol9
import GWMemoir.P1Prop29

/-!
# The charts at a twisted nodal centre: isomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12.  For a chart
with the conditions `P1hfOK`:

* **`p1hf_iso`**: an isomorphism of two objects forces equal gluing parameters and is the identity
  of the domain.  On the main sphere it is a Möbius map `m` with `m(e₀) = e₀` which moves `e₂`
  little; away from the node `V ∘ m` is `2κ`-close to `V`, so `m` moves `e₁` by at most `ε`
  (`sep`), and then `m(e₁) = e₁` (`sig`).
* **`p1hf_inj`**: isomorphic objects have the same parameter; `p1hf_iso_eq`: there is at most one
  isomorphism.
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

/-- The main sphere is a component of the nodal domain. -/
lemma p1hf_par_main (s : Fin 3) :
    P1soPar (p1NDom0 s) (Sum.inl (pt 0) : S22) fun z => (Sum.inl z : S22) :=
  p1soG_par (k := 1) (ψ := (NodalSurface.Iso.refl (p1NDom0 s)).φ)
    (NodalSurface.Iso.refl (p1NDom0 s)).holo 0

/-- **An automorphism of the nodal domain is a Möbius map on the main sphere**, which fixes `e₀`
and `e₂`. -/
theorem p1hf_iso0_main (s : Fin 3) (f : (p1NDom0 s).Iso (p1NDom0 s)) :
    ∃ m : HolAutS2, (∀ z : S2, f.φ (Sum.inl z : S22) = (Sum.inl (m.φ z) : S22)) ∧
      m.φ (pt 0) = pt 0 ∧ m.φ (pt 2) = pt 2 := by
  have hm0 : f.φ (Sum.inl (pt 0) : S22) = (Sum.inl (pt 0) : S22) := by
    have := f.marked (p1NMain s)
    rwa [p1NDom0_marked_main] at this
  have h1 := p1hc_par_iso f (p1hf_par_main s)
  obtain ⟨m, hm⟩ := p1hc_par_unique h1 (p1hf_par_main s) (congrArg (p1soK (p1NDom0 s)) hm0)
  have hm' : ∀ z : S2, f.φ (Sum.inl z : S22) = (Sum.inl (m.φ z) : S22) := hm
  refine ⟨m, hm', Sum.inl_injective ((hm' (pt 0)).symm.trans hm0), ?_⟩
  have h2 : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ (p1NDom0 s).nodes := rfl
  have h3 := Set.mem_image_of_mem (Sym2.map f.φ) h2
  have h4 : (Sym2.map f.φ) '' (p1NDom0 s).nodes = (p1NDom0 s).nodes := f.nodes
  rw [h4] at h3
  have h5 : Sym2.map f.φ s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) =
      s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := h3
  have h6 : f.φ (Sum.inl (pt 2) : S22) ∈ s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := by
    rw [← h5]; exact Sym2.mem_mk_left _ _
  rw [hm'] at h6
  rcases Sym2.mem_iff.1 h6 with h7 | h7
  · exact Sum.inl_injective h7
  · exact absurd h7 (by simp)

/-- An automorphism of the nodal domain which fixes `e₁` on the main sphere is the identity. -/
theorem p1hf_iso0_id (s : Fin 3) (f : (p1NDom0 s).Iso (p1NDom0 s))
    (hf : f.φ (Sum.inl (pt 1) : S22) = (Sum.inl (pt 1) : S22)) (z : S22) : f.φ z = z := by
  have hm0 : f.φ (Sum.inl (pt 0) : S22) = (Sum.inl (pt 0) : S22) := by
    have := f.marked (p1NMain s)
    rwa [p1NDom0_marked_main] at this
  have hg0 : f.φ (Sum.inr (pt 0) : S22) = (Sum.inr (pt 0) : S22) := by
    have := f.marked (p1NGhost s 0)
    rwa [p1NDom0_marked_ghost0] at this
  have hg1 : f.φ (Sum.inr (pt 1) : S22) = (Sum.inr (pt 1) : S22) := by
    have := f.marked (p1NGhost s 1)
    rwa [p1NDom0_marked_ghost1] at this
  let g : twoSpheres.Iso twoSpheres :=
    { φ := f.φ
      holo := f.holo
      marked := fun i => by
        fin_cases i
        · exact hm0
        · exact hf
        · exact hg0
        · exact hg1
      nodes := f.nodes }
  exact nodeU_iso_apply g z

section Sa

variable {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}

/-- The marked points of `S_a` before the Möbius normalization. -/
lemma p1hf_mobInv_marked (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    nodeSa_mobInv (nodeSa_c a) (pt 0) = pt 0 ∧ nodeSa_mobInv (nodeSa_c a) (-pt 2) = pt 1 ∧
      nodeSa_mobInv (nodeSa_c a) (pt 2) = nodeU_chart.symm (nodeSa_c a) ∧
      nodeSa_mobInv (nodeSa_c a) (nodeSa_marked a 3) =
        nodeU_chart.symm (nodeSa_c a * -Complex.I) := by
  have h2 : nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a * sig (pt 0))) = pt 2 :=
    nodeSa_Psi_marked ha0 ha 2
  have h3 : nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a * sig (pt 1))) =
    nodeSa_marked a 3 := nodeSa_Psi_marked ha0 ha 3
  rw [nodeSa_sig_pt0, mul_one] at h2
  rw [nodeSa_sig_pt1] at h3
  exact ⟨p1ng_mobInv_eq ha0 ha (nodeSa_Psi_marked ha0 ha 0),
    p1ng_mobInv_eq ha0 ha (nodeSa_Psi_marked ha0 ha 1), p1ng_mobInv_eq ha0 ha h2,
    p1ng_mobInv_eq ha0 ha h3⟩

/-- **An isomorphism of two glued domains is a Möbius map before the normalizations**: it fixes
`e₀` and carries the marked points `χ⁻¹(c)`, `χ⁻¹(-ic)` to those of `c' = c(a')`. -/
theorem p1hf_isoSa_main (s : Fin 3) (f : (p1NDomSa s a ha0 ha).Iso (p1NDomSa s a' ha0' ha')) :
    ∃ m : HolAutS2, (∀ z : S2, nodeSa_mobInv (nodeSa_c a') (f.φ z) =
        m.φ (nodeSa_mobInv (nodeSa_c a) z)) ∧ m.φ (pt 0) = pt 0 ∧
      m.φ (nodeU_chart.symm (nodeSa_c a)) = nodeU_chart.symm (nodeSa_c a') ∧
      m.φ (nodeU_chart.symm (nodeSa_c a * -Complex.I)) =
        nodeU_chart.symm (nodeSa_c a' * -Complex.I) := by
  let m : HolAutS2 := p1MAutComp (p1pqMinv ha0 ha).symm
    (p1MAutComp (p1nnHolOfSa s f) (p1pqMinv ha0' ha'))
  have hm : ∀ z : S2, nodeSa_mobInv (nodeSa_c a') (f.φ z) =
      m.φ (nodeSa_mobInv (nodeSa_c a) z) := fun z => by
    change _ = (p1pqMinv ha0' ha').φ (f.φ ((p1pqMinv ha0 ha).ψ (nodeSa_mobInv (nodeSa_c a) z)))
    rw [← p1pqMinv_φ ha0 ha, (p1pqMinv ha0 ha).left]
    exact (p1pqMinv_φ ha0' ha' _).symm
  have hk : ∀ i, f.φ (nodeSa_marked a (p1NLab s i)) = nodeSa_marked a' (p1NLab s i) := f.marked
  have e0 : f.φ (pt 0 : S2) = (pt 0 : S2) := by
    have := hk (p1NMain s)
    rwa [p1NLab_main] at this
  have e2 : f.φ (pt 2 : S2) = (pt 2 : S2) := by
    have := hk (p1NGhost s 0)
    rwa [p1NLab_ghost0] at this
  have e3 : f.φ (nodeSa_marked a 3) = nodeSa_marked a' 3 := by
    have := hk (p1NGhost s 1)
    rwa [p1NLab_ghost1] at this
  obtain ⟨p0, -, p2, p3⟩ := p1hf_mobInv_marked ha0 ha
  obtain ⟨q0, -, q2, q3⟩ := p1hf_mobInv_marked ha0' ha'
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · have := hm (pt 0)
    rwa [e0, p0, q0, eq_comm] at this
  · have := hm (pt 2)
    rwa [e2, p2, q2, eq_comm] at this
  · have := hm (nodeSa_marked a 3)
    rwa [e3, p3, q3, eq_comm] at this

/-- An isomorphism of two glued domains which fixes `-e₂` exists only for `a = a'` and is the
identity. -/
theorem p1hf_isoSa_id (s : Fin 3) (f : (p1NDomSa s a ha0 ha).Iso (p1NDomSa s a' ha0' ha'))
    (hf : f.φ (-pt 2 : S2) = (-pt 2 : S2)) : a = a' ∧ ∀ z, f.φ z = z := by
  have hm : ∀ i, f.φ (nodeSa_marked a (p1NLab s i)) = nodeSa_marked a' (p1NLab s i) := f.marked
  let g : (nodeSa_surf a ha0 ha).Iso (nodeSa_surf a' ha0' ha') :=
    { φ := f.φ
      holo := f.holo
      marked := fun l => by
        change f.φ (nodeSa_marked a l) = nodeSa_marked a' l
        fin_cases l
        · have := hm (p1NMain s)
          rwa [p1NLab_main] at this
        · exact hf
        · have := hm (p1NGhost s 0)
          rwa [p1NLab_ghost0] at this
        · have := hm (p1NGhost s 1)
          rwa [p1NLab_ghost1] at this
      nodes := f.nodes }
  exact nodeSa_iso_eq g

end Sa

/-! ## 2. The slice point is fixed -/

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {D : P1hfDat} {κ e ε : ℝ} (h : P1hfRad hA δ h0 hmono hD D κ e ε)

local notation "ηη" => p1NEta hA δ h0 hmono hD

include h in
/-- The maps over `a = 0` are `κ`-close to the centre. -/
lemma p1hf_map0_close {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r) (y : twoSpheres.S) :
    dist (p1hfMap0 D.A (ηη x) y) (p1hfV D.A y) < κ := h.mod y _ _ (h.clo0 x hx y)

include h in
lemma P1hfRad.ε_nonneg : 0 ≤ ε := by
  by_contra hε
  push Not at hε
  obtain ⟨z, -, -, hz⟩ := h.sep ⟨id, id, contMDiff_id, contMDiff_id, fun _ => rfl, fun _ => rfl,
    fun y v => by rw [mfderiv_id]; rfl⟩ rfl (by simpa using (p1hfRho_pos _).le)
      (by simpa using (p1hfRho_pos _).le) (by simpa using hε)
  have := h.κpos
  simp only [id, dist_self] at hz
  linarith

include h in
/-- **The slice point is fixed**: a Möbius map `m` with `m(e₀) = e₀` which moves `e₂` little and
satisfies `W'(m(z)) = W(z)` for the two maps `W`, `W'` of the chart, where both points are away from
the node, fixes `e₁`. -/
theorem p1hf_slice {x x' : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r) (hx' : ‖x'‖ < D.r)
    (m : HolAutS2) (hm0 : m.φ (pt 0) = pt 0) (h1 : dist (m.φ (pt 2)) (pt 2) ≤ p1hfRho D.s₁)
    (h2 : dist (m.ψ (pt 2)) (pt 2) ≤ p1hfRho D.s₁)
    (hc : ∀ z, P1hfFar (p1hfRho D.s₁) z → P1hfFar (p1hfRho D.s₁) (m.φ z) →
      p1hfMap0 D.A (ηη x') (Sum.inl (m.φ z)) = p1hfMap0 D.A (ηη x) (Sum.inl z)) :
    m.φ (pt 1) = pt 1 := by
  have hle : dist (m.φ (pt 1)) (pt 1) ≤ ε := by
    by_contra hlt
    obtain ⟨z, hz, hmz, hd⟩ := h.sep m hm0 h1 h2 (not_le.1 hlt)
    have e1 := p1hf_map0_close h hx' (Sum.inl (m.φ z))
    have e2 := p1hf_map0_close h hx (Sum.inl z)
    have e3 : dist (p1hfMap0 D.A (ηη x) (Sum.inl z)) (p1hfV D.A (Sum.inl (m.φ z))) < κ :=
      (congrArg (fun q => dist q (p1hfV D.A (Sum.inl (m.φ z)))) (hc z hz hmz)).symm.trans_lt e1
    have e4 := dist_triangle_left (p1hfV D.A (Sum.inl (m.φ z))) (p1hfV D.A (Sum.inl z))
      (p1hfMap0 D.A (ηη x) (Sum.inl z))
    linarith
  refine h.sig x' hx' _ hle ?_
  exact (hc (pt 1) (h.far _ (by rw [dist_self]; exact h.ε_nonneg)) (h.far _ hle)).trans
    (p1hf_map0_sigma D.A x)

/-! ## 3. Isomorphisms of the objects -/

section Obj

variable {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hO : P1hfOK hA δ h0 hmono hD D)
  (x x' : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D)

include h in
lemma p1hf_iso_zero (φ : (p1NDom0 D.lab).Iso (p1NDom0 D.lab))
    (hc : ∀ z : S22, p1hfMap0 D.A (ηη x'.1.2) (φ.φ z) = p1hfMap0 D.A (ηη x.1.2) z) :
    ∀ z, φ.φ z = z := by
  obtain ⟨m, hm, m0, m2⟩ := p1hf_iso0_main D.lab φ
  have hρ := (p1hfRho_pos D.s₁).le
  have m2' : m.ψ (pt 2) = pt 2 := by
    have := m.left (pt 2)
    rwa [m2] at this
  have := p1hf_slice h (p1hf_norm_lt x) (p1hf_norm_lt x') m m0 (by rw [m2, dist_self]; exact hρ)
    (by rw [m2', dist_self]; exact hρ) fun z _ _ =>
      (congrArg (p1hfMap0 D.A (ηη x'.1.2)) (hm z)).symm.trans (hc (Sum.inl z))
  refine p1hf_iso0_id D.lab φ ((hm (pt 1)).trans ?_)
  rw [this]

include h in
lemma p1hf_iso_ne (ha0 : x.1.1 ≠ 0) (ha0' : x'.1.1 ≠ 0)
    (φ : (p1NDomSa D.lab x.1.1 ha0 (p1hf_a_half x)).Iso
      (p1NDomSa D.lab x'.1.1 ha0' (p1hf_a_half x')))
    (hc : ∀ z : S2, p1hfMapSa D.A β x'.1.1 (ηη x'.1.2) (φ.φ z) =
      p1hfMapSa D.A β x.1.1 (ηη x.1.2) z) :
    x.1.1 = x'.1.1 ∧ ∀ z, φ.φ z = z := by
  have ha := p1hf_a_half x
  have ha' := p1hf_a_half x'
  obtain ⟨m, hm, m0, m2, m3⟩ := p1hf_isoSa_main D.lab φ
  have hG' : ∀ y : S2, p1hfGl D.A β x'.1.1 (p1NPre p1NLoc (ηη x'.1.2)) (m.φ y) =
      p1hfGl D.A β x.1.1 (p1NPre p1NLoc (ηη x.1.2)) y := fun y => by
    have h1 := hc (nodeSa_mob (nodeSa_c x.1.1) y)
    have h2 := hm (nodeSa_mob (nodeSa_c x.1.1) y)
    have h3 := nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) y
    have h4 := congrArg (p1hfGl D.A β x'.1.1 (p1NPre p1NLoc (ηη x'.1.2)))
      (h2.trans (congrArg m.φ h3))
    exact h4.symm.trans (h1.trans
      (congrArg (p1hfGl D.A β x.1.1 (p1NPre p1NLoc (ηη x.1.2))) h3))
  have n1 := h.nod _ _ ha0 (p1hf_a_lt x) ha0' (p1hf_a_lt x') m m0 m2 m3
  have hs : ∀ {p q : S2}, m.φ p = q → m.symm.φ q = p := fun {p q} hpq => by
    change m.ψ q = p
    rw [← hpq, m.left]
  have n2 := h.nod _ _ ha0' (p1hf_a_lt x') ha0 (p1hf_a_lt x) m.symm (hs m0) (hs m2) (hs m3)
  have h1 := p1hf_slice h (p1hf_norm_lt x) (p1hf_norm_lt x') m m0 n1 n2 fun z hz hmz =>
    (p1hf_far_main h hβ ha0' (p1hf_a_lt x') _ hmz).symm.trans
      ((hG' z).trans (p1hf_far_main h hβ ha0 (p1hf_a_lt x) _ hz))
  refine p1hf_isoSa_id D.lab φ ?_
  have h2 := hm (-pt 2)
  rw [(p1hf_mobInv_marked ha0 ha).2.1, h1] at h2
  have h3 := congrArg (nodeSa_mob (nodeSa_c x'.1.1)) h2
  exact ((nodeSa_mob_mobInv (nodeSa_c_ne_one ha0' ha') (nodeSa_c_ne_I ha0' ha') _).symm.trans
    h3).trans nodeSa_mob_pt1

include h in
lemma p1hf_eq_zero (φ : (p1NDom0 D.lab).Iso (p1NDom0 D.lab))
    (hc : ∀ z : S22, p1hfMap0 D.A (ηη x'.1.2) (φ.φ z) = p1hfMap0 D.A (ηη x.1.2) z) :
    p1hfMap0 D.A (ηη x.1.2) = p1hfMap0 D.A (ηη x'.1.2) :=
  funext fun z => (hc z).symm.trans
    (congrArg (p1hfMap0 D.A (ηη x'.1.2)) (p1hf_iso_zero h x x' φ hc z))

include h in
lemma p1hf_eq_ne (ha0 : x.1.1 ≠ 0) (ha0' : x'.1.1 ≠ 0)
    (φ : (p1NDomSa D.lab x.1.1 ha0 (p1hf_a_half x)).Iso
      (p1NDomSa D.lab x'.1.1 ha0' (p1hf_a_half x')))
    (hc : ∀ z : S2, p1hfMapSa D.A β x'.1.1 (ηη x'.1.2) (φ.φ z) =
      p1hfMapSa D.A β x.1.1 (ηη x.1.2) z) :
    x.1.1 = x'.1.1 ∧
      p1hfMapSa D.A β x.1.1 (ηη x.1.2) = p1hfMapSa D.A β x.1.1 (ηη x'.1.2) := by
  obtain ⟨haa, hid⟩ := p1hf_iso_ne h x x' ha0 ha0' φ hc
  refine ⟨haa, funext fun z => (hc z).symm.trans
    ((congrArg (p1hfMapSa D.A β x'.1.1 (ηη x'.1.2)) (hid z)).trans ?_)⟩
  rw [haa]

/-- **An isomorphism of two objects of the chart forces equal gluing parameters and equal maps.** -/
theorem p1hf_iso (f : (p1hfObj hO x).Iso (p1hfObj hO x')) :
    x.1.1 = x'.1.1 ∧
      (x.1.1 = 0 → p1hfMap0 D.A (ηη x.1.2) = p1hfMap0 D.A (ηη x'.1.2)) ∧
      (x.1.1 ≠ 0 → p1hfMapSa D.A β x.1.1 (ηη x.1.2) = p1hfMapSa D.A β x.1.1 (ηη x'.1.2)) := by
  obtain ⟨κ, e, ε, h⟩ := id hO
  by_cases ha0 : x.1.1 = 0 <;> by_cases ha0' : x'.1.1 = 0
  · have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hfObj0 hO x → α' = p1hfObj0 hO x' →
        α.Iso α' → p1hfMap0 D.A (ηη x.1.2) = p1hfMap0 D.A (ηη x'.1.2) := by
      rintro _ _ rfl rfl f
      exact p1hf_eq_zero h x x' f.φ f.comm
    exact ⟨ha0.trans ha0'.symm,
      fun _ => key _ _ (p1hfObj_of_zero hO x ha0) (p1hfObj_of_zero hO x' ha0') f,
      fun hne => absurd ha0 hne⟩
  · exfalso
    have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hfObj0 hO x → α' = p1hfObjSa hO x' ha0' →
        α.Iso α' → False := by
      rintro _ _ rfl rfl f
      exact p1np_not_iso D.lab (ha0 := ha0') (ha := p1hf_a_half x') f.φ
    exact key _ _ (p1hfObj_of_zero hO x ha0) (p1hfObj_of_ne hO x' ha0') f
  · exfalso
    have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hfObj0 hO x' → α' = p1hfObjSa hO x ha0 →
        α.Iso α' → False := by
      rintro _ _ rfl rfl f
      exact p1np_not_iso D.lab (ha0 := ha0) (ha := p1hf_a_half x) f.φ
    exact key _ _ (p1hfObj_of_zero hO x' ha0') (p1hfObj_of_ne hO x ha0) f.symm
  · have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hfObjSa hO x ha0 →
        α' = p1hfObjSa hO x' ha0' → α.Iso α' → x.1.1 = x'.1.1 ∧
          p1hfMapSa D.A β x.1.1 (ηη x.1.2) = p1hfMapSa D.A β x.1.1 (ηη x'.1.2) := by
      rintro _ _ rfl rfl f
      exact p1hf_eq_ne h x x' ha0 ha0' f.φ f.comm
    obtain ⟨haa, hm⟩ := key _ _ (p1hfObj_of_ne hO x ha0) (p1hfObj_of_ne hO x' ha0') f
    exact ⟨haa, fun h' => absurd h' ha0, fun _ => hm⟩

/-- **Every automorphism of an object is the identity**: the isotropy of the chart is trivial. -/
theorem p1hf_aut (g : (p1hfObj hO x).Iso (p1hfObj hO x)) : g = StableMap.Iso.refl _ := by
  obtain ⟨κ, e, ε, h⟩ := id hO
  by_cases ha0 : x.1.1 = 0
  · have key : ∀ α : StableMap omS2 3 3 (δ 0), α = p1hfObj0 hO x →
        ∀ g : α.Iso α, g = StableMap.Iso.refl _ := by
      rintro _ rfl g
      exact StableMap.Iso.ext fun z => p1hf_iso_zero h x x g.φ g.comm z
    exact key _ (p1hfObj_of_zero hO x ha0) g
  · have key : ∀ α : StableMap omS2 3 3 (δ 0), α = p1hfObjSa hO x ha0 →
        ∀ g : α.Iso α, g = StableMap.Iso.refl _ := by
      rintro _ rfl g
      exact StableMap.Iso.ext fun z => (p1hf_iso_ne h x x ha0 ha0 g.φ g.comm).2 z
    exact key _ (p1hfObj_of_ne hO x ha0) g

/-! ## 4. The object map is injective up to isomorphism -/

/-- The twist does not change injectivity: equal twisted glued maps come from equal glued maps. -/
lemma p1hf_gl_of_mapSa {T : P1hdTw twoSpheres} {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    {η η' : Section E2 twoSpheres} (hm : p1hfMapSa T β a η = p1hfMapSa T β a η') (y : S2) :
    p1NGl β a (p1NPre p1NLoc η) y = p1NGl β a (p1NPre p1NLoc η') y := by
  have h1 := congrFun hm (nodeSa_mob (nodeSa_c a) y)
  unfold p1hfMapSa at h1
  rw [nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)] at h1
  exact p1Mob_injective _ h1

/-- **Isomorphic objects have the same parameter** (Proposition 3.12), for the standard neck charts
with shifts `s₀ⱼ = 1`. -/
theorem p1hf_inj (h1 : ∀ j, A.s0 j = 1) (f : (p1hfObj hO x).Iso (p1hfObj hO x')) : x = x' := by
  obtain ⟨κ, e, ε, h⟩ := id hO
  obtain ⟨ha, hz, hne⟩ := p1hf_iso hO x x' f
  refine Subtype.ext (congrArg (fun z : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ D.r => z.1)
    (?_ : p1hfOld x = p1hfOld x'))
  refine p1np_pt_eq (p1hfOld x) (p1hfOld x') ha ?_
  change ηη x.1.2 = ηη x'.1.2
  by_cases ha0 : x.1.1 = 0
  · exact funext fun y => p1np_pre_inj (p1Mob_injective _ (congrFun (hz ha0) y))
  · have hmem := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2.1
    have hmem' := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2.1
    have hhalf := p1hf_a_half x
    obtain ⟨ζ, hN⟩ := (h.rad.glu x.1.2 (p1hf_norm_lt x)).neck
    obtain ⟨ζ', hN'⟩ := (h.rad.glu x'.1.2 (p1hf_norm_lt x')).neck
    have hK := p1np_saK (hσ := hσ) (hβ := hβ) ha0 hmem.1 x.1.2 hmem.2.1
    have hK' : SaK A δ h0 hmono hβ x.1.1 x'.1.2.1 := by
      rw [ha]
      exact p1np_saK (hσ := hσ) (hβ := hβ) (ha ▸ ha0) hmem'.1 x'.1.2 hmem'.2.1
    obtain ⟨hc, hm, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x.1.2
    obtain ⟨hc', hm', hr', -⟩ := p1NEta_spec hA δ h0 hmono hD x'.1.2
    exact p1np_eta_eq_sa hA δ h0 hmono hβ h1 ha0 hhalf hK hK' hc hc' hm hm' hr hr' hN hN'
      (p1hf_gl_of_mapSa ha0 hhalf (hne ha0))

/-- **There is at most one isomorphism between two objects of the chart.** -/
theorem p1hf_iso_eq (h1 : ∀ j, A.s0 j = 1) (f g : (p1hfObj hO x).Iso (p1hfObj hO x')) : f = g := by
  obtain rfl := p1hf_inj hO x x' h1 f
  rw [p1hf_aut hO x f, p1hf_aut hO x g]

end Obj

end GWMemoir
