import SFT.Building.PartialMatching

/-!
# Isomorphisms of partial matchings

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.4.

`N`, `N'` are matchings of buildings with additional trivial cylinders, and `M`, `M'` the partial matchings of the parts without trivial cylinders.

* **`Building.exists_isMap_of_core`**: a pair `(f, g)` which maps `M` to `M'` extends to a pair which maps `N` to `N'`.
* **`Building.isPMap_of_isMap`**: every pair which maps `N` to `N'` restricts to a pair which maps `M` to `M'`.
* **`Building.isMap_unique`**: the extension is unique.
* **`Building.card_isMap`**: the numbers of the pairs are the same.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

namespace Building

open CylEnd NodedSurface

variable {v u v' u' : Building H k δ} [T2Space Q] {hk : 3 ≤ k} {hδ : ∀ o, 0 < δ o} (hδ' : ∀ o, δ o < 2 * Real.pi) {S S' S₁ S₁' : Type} [Finite S] [Finite S'] [Finite S₁] [Finite S₁']
  {hv : v.data.top = 0} {hu : u.data.top = 0} {hv' : v'.data.top = 0} {hu' : u'.data.top = 0}
  {P : S → orbits H} {P' : S' → orbits H} {P₁ : S₁ → orbits H} {P₁' : S₁' → orbits H}
  {N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)} {N' : Matching (plus P₁ hk hδ hv') (plus P₁' hk hδ hu')} {M : PMatching v u} {M' : PMatching v' u'}
  {f : Iso v v'} {g : Iso u u'}

theorem IsPMap.mem_range (h : IsPMap f g M M') (y : u.data.neg) : g.negE y ∈ range M'.e ↔ y ∈ range M.e := by
  constructor
  · rintro ⟨⟨z', hz'⟩, h1⟩
    obtain ⟨z, rfl⟩ := f.posE.surjective z'
    rw [h.e z ((h.dom z).1 hz')] at h1
    exact ⟨_, g.negE.injective h1⟩
  · rintro ⟨⟨z, hz⟩, rfl⟩
    exact ⟨⟨_, (h.dom z).2 hz⟩, h.e z hz _⟩

/-- The bijection of the cylinders below. -/
theorem exists_lowEquiv (hM : IsCore N M) (hM' : IsCore N' M') (h : IsPMap f g M M') :
    ∃ σ : S ≃ S₁, ∀ s y, N.e (cylP s) = oldN y → N'.e (cylP (σ s)) = oldN (g.negE y) := by
  have h1 : ∀ s, ∃ s₁, ∀ y, N.e (cylP s) = oldN y → N'.e (cylP s₁) = oldN (g.negE y) := fun s => by
    obtain ⟨y, hy⟩ := hM.e_cyl s
    obtain ⟨s₁, hs₁⟩ := hM'.exists_cylP (y := g.negE y) (fun h2 => hM.notMem_range hy ((h.mem_range y).1 h2))
    exact ⟨s₁, fun y' hy' => by rw [← oldN_inj (hy.symm.trans hy')]; exact hs₁⟩
  choose σ hσ using h1
  refine ⟨Equiv.ofBijective σ ⟨fun s t hst => ?_, fun s₁ => ?_⟩, hσ⟩
  · obtain ⟨y, hy⟩ := hM.e_cyl s
    obtain ⟨y', hy'⟩ := hM.e_cyl t
    have h2 := (hσ s y hy).symm.trans ((congrArg (fun s => N'.e (cylP s)) hst).trans (hσ t y' hy'))
    have h3 := g.negE.injective (oldN_inj h2)
    exact cylP_inj (N.e.injective (hy.trans ((congrArg oldN h3).trans hy'.symm)))
  · obtain ⟨y₁, hy₁⟩ := hM'.e_cyl s₁
    obtain ⟨y, rfl⟩ := g.negE.surjective y₁
    obtain ⟨s, hs⟩ := hM.exists_cylP (y := y) (fun h2 => hM'.notMem_range hy₁ ((h.mem_range y).2 h2))
    exact ⟨s, cylP_inj (N'.e.injective ((hσ s y hs).trans hy₁.symm))⟩

/-- The bijection of the cylinders above. -/
theorem exists_uppEquiv (hM : IsCore N M) (hM' : IsCore N' M') (h : IsPMap f g M M') :
    ∃ τ : S' ≃ S₁', ∀ s z, N.e (oldP z) = cylN s → N'.e (oldP (f.posE z)) = cylN (τ s) := by
  have h1 : ∀ s, ∃ s₁, ∀ z, N.e (oldP z) = cylN s → N'.e (oldP (f.posE z)) = cylN s₁ := fun s => by
    obtain ⟨z, hz⟩ := hM.exists_oldP s
    obtain ⟨s₁, hs₁⟩ := hM'.e_free (f.posE z) fun h2 => hM.notMem_dom hz ((h.dom z).1 h2)
    exact ⟨s₁, fun z' hz' => by rw [← oldP_inj (N.e.injective (hz.trans hz'.symm))]; exact hs₁⟩
  choose τ hτ using h1
  refine ⟨Equiv.ofBijective τ ⟨fun s t hst => ?_, fun s₁ => ?_⟩, hτ⟩
  · obtain ⟨z, hz⟩ := hM.exists_oldP s
    obtain ⟨z', hz'⟩ := hM.exists_oldP t
    have h2 := (hτ s z hz).trans ((congrArg cylN hst).trans (hτ t z' hz').symm)
    have h3 := f.posE.injective (oldP_inj (N'.e.injective h2))
    exact cylN_inj (hz.symm.trans ((congrArg (fun z => N.e (oldP z)) h3).trans hz'))
  · obtain ⟨z₁, hz₁⟩ := hM'.exists_oldP s₁
    obtain ⟨z, rfl⟩ := f.posE.surjective z₁
    obtain ⟨s, hs⟩ := hM.e_free z fun h2 => hM'.notMem_dom hz₁ ((h.dom z).2 h2)
    exact ⟨s, cylN_inj ((hτ s z hs).symm.trans hz₁)⟩

include hδ' in
/-- **Isomorphisms of the partial matchings extend to the cylinders.** -/
theorem exists_isMap_of_core (hM : IsCore N M) (hM' : IsCore N' M') (h : IsPMap f g M M') :
    ∃ (F : Iso (plus P hk hδ hv) (plus P₁ hk hδ hv')) (G : Iso (plus P' hk hδ hu) (plus P₁' hk hδ hu')), Matching.IsMap F G N N' ∧ (∀ y, F.φ.φ (old P hk hδ hv y) = old P₁ hk hδ hv' (f.φ.φ y)) ∧
      ∀ y, G.φ.φ (old P' hk hδ hu y) = old P₁' hk hδ hu' (g.φ.φ y) := by
  obtain ⟨σ, hσ⟩ := exists_lowEquiv hM hM' h
  obtain ⟨τ, hτ⟩ := exists_uppEquiv hM hM' h
  have oσ : ∀ s, P₁ (σ s) = P s := fun s => by
    obtain ⟨y, hy⟩ := hM.e_cyl s
    have h1 := N.orbit (cylP s)
    have h2 := N'.orbit (cylP (σ s))
    rw [hy] at h1
    rw [hσ s y hy] at h2
    exact Option.some_injective _ ((orbit_p0 _).symm.trans (h2.trans ((g.orbit hk hδ hδ' y.1).trans (h1.symm.trans (orbit_p0 _)))))
  have oτ : ∀ s, P₁' (τ s) = P' s := fun s => by
    obtain ⟨z, hz⟩ := hM.exists_oldP s
    have h1 := N.orbit (oldP z)
    have h2 := N'.orbit (oldP (f.posE z))
    rw [hz] at h1
    rw [hτ s z hz] at h2
    exact Option.some_injective _ ((orbit_pI _).symm.trans (h2.symm.trans ((f.orbit hk hδ hδ' z.1).trans (h1.trans (orbit_pI _)))))
  have rσ : ∀ s, ∃ b : ℝ, (P s).1.k • (b : S¹) = 0 ∧ ∀ y, N.e (cylP s) = oldN y → ∀ r : ℝ, N'.angle (cylP (σ s)) = Prod.map ((shift (r, b)).D p0) (g.φ.D y.1) '' N.angle (cylP s) := fun s => by
    obtain ⟨y, hy⟩ := hM.e_cyl s
    obtain ⟨h1, h2⟩ := angle_cylP N hy
    obtain ⟨h3, h4⟩ := angle_cylP N' (hσ s y hy)
    rw [oσ] at h4
    obtain ⟨b, hb, h5⟩ := exists_rot_z g.φ (y := y.1) (l := u.dom.IsDirLimit u.data.u y.1) (l' := u'.dom.IsDirLimit u'.data.u (g.φ.φ y.1)) (fun h => g.isDirLimit_iff.2 h)
      (fun hw h h' => dirLimit_unique (hk := hk) (hδ := hδ) hδ' u' (Or.inr (g.negE y).2) hw h h') h1 h3 h2 h4
    exact ⟨b, hb, fun y' hy' r => by rw [← oldN_inj (hy.symm.trans hy')]; exact h5 r⟩
  have rτ : ∀ s, ∃ b : ℝ, (P' s).1.k • (b : S¹) = 0 ∧ ∀ z, N.e (oldP z) = cylN s → ∀ r : ℝ, N'.angle (oldP (f.posE z)) = Prod.map (f.φ.D z.1) ((shift (r, b)).D pI) '' N.angle (oldP z) := fun s => by
    obtain ⟨z, hz⟩ := hM.exists_oldP s
    obtain ⟨h1, h2⟩ := angle_cylN N hz
    obtain ⟨h3, h4⟩ := angle_cylN N' (hτ s z hz)
    rw [oτ] at h4
    obtain ⟨b, hb, h5⟩ := exists_rot_e f.φ (y := z.1) (l := v.dom.IsDirLimit v.data.u z.1) (l' := v'.dom.IsDirLimit v'.data.u (f.φ.φ z.1)) (fun h => f.isDirLimit_iff.2 h)
      (fun hw h h' => dirLimit_unique (hk := hk) (hδ := hδ) hδ' v' (Or.inl (f.posE z).2) hw h h') h1 h3 h2 h4
    exact ⟨b, hb, fun z' hz' r => by rw [← oldP_inj (N.e.injective (hz.trans hz'.symm))]; exact h5 r⟩
  choose b hb hb' using rσ
  choose c hc hc' using rτ
  let F := plusMap hk hδ hv hv' f σ oσ b hb
  let G := plusMap hk hδ hu hu' g τ oτ c hc
  have F1 : ∀ z, F.posE (oldP z) = oldP (f.posE z) := fun z => rfl
  have F2 : ∀ s, F.posE (cylP s) = cylP (σ s) := fun s => Subtype.ext (congrArg (cyl P₁ hk hδ hv' (σ s)) (shift_p0 _))
  have G1 : ∀ y, G.negE (oldN y) = oldN (g.negE y) := fun y => rfl
  have G2 : ∀ s, G.negE (cylN s) = cylN (τ s) := fun s => Subtype.ext (congrArg (cyl P₁' hk hδ hu' (τ s)) (shift_pI _))
  refine ⟨F, G, ⟨fun x => ?_, fun x => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · rcases pos_cases x with ⟨z, rfl⟩ | ⟨s, rfl⟩
    · by_cases hz : z ∈ M.dom
      · rw [F1, hM.e_old ⟨z, hz⟩, G1, hM'.e_old ⟨_, (h.dom z).2 hz⟩, h.e z hz]
      · obtain ⟨s, hs⟩ := hM.e_free z hz
        rw [F1, hτ s z hs, hs, G2]
    · obtain ⟨y, hy⟩ := hM.e_cyl s
      rw [F2, hσ s y hy, hy, G1]
  · rcases pos_cases x with ⟨z, rfl⟩ | ⟨s, rfl⟩
    · have d1 : F.φ.D (oldP z).1 = f.φ.D z.1 := D_plusMap_old _ _ _ _ _ _
      by_cases hz : z ∈ M.dom
      · have d2 : ∀ y, G.φ.D (oldN y).1 = g.φ.D y.1 := fun y => D_plusMap_old _ _ _ _ _ _
        rw [F1, hM'.angle ⟨_, (h.dom z).2 hz⟩, h.angle z hz, hM.angle ⟨z, hz⟩, hM.e_old ⟨z, hz⟩, d1, d2]
      · obtain ⟨s, hs⟩ := hM.e_free z hz
        have d2 : G.φ.D (cylN s).1 = (shift (disp P' g c s)).D pI := D_plusMap_cyl _ _ _ _ _ _ _
        rw [F1, hs, d1, d2]
        exact hc' s z hs _
    · obtain ⟨y, hy⟩ := hM.e_cyl s
      have d1 : F.φ.D (cylP s).1 = (shift (disp P f b s)).D p0 := D_plusMap_cyl _ _ _ _ _ _ _
      have d2 : G.φ.D (oldN y).1 = g.φ.D y.1 := D_plusMap_old _ _ _ _ _ _
      rw [F2, hy, d1, d2]
      exact hb' s y hy _

section Parts

variable {F : Iso (plus P hk hδ hv) (plus P₁ hk hδ hv')} {G : Iso (plus P' hk hδ hu) (plus P₁' hk hδ hu')}

/-- **Every isomorphism of the matchings restricts to the partial matchings.** -/
theorem isPMap_of_isMap (hM : IsCore N M) (hM' : IsCore N' M') (h : Matching.IsMap F G N N') (hF : ∀ y, F.φ.φ (old P hk hδ hv y) = old P₁ hk hδ hv' (f.φ.φ y))
    (hG : ∀ y, G.φ.φ (old P' hk hδ hu y) = old P₁' hk hδ hu' (g.φ.φ y)) : IsPMap f g M M' := by
  have F1 : ∀ z, F.posE (oldP z) = oldP (f.posE z) := fun z => Subtype.ext (hF z.1)
  have G1 : ∀ y, G.negE (oldN y) = oldN (g.negE y) := fun y => Subtype.ext (hG y.1)
  have hd : ∀ z, f.posE z ∈ M'.dom ↔ z ∈ M.dom := fun z => by
    rw [hM'.mem_dom, hM.mem_dom, ← F1, h.e]
    constructor
    · rintro ⟨y', hy'⟩
      obtain ⟨y, rfl⟩ := g.negE.surjective y'
      exact ⟨y, G.negE.injective (hy'.trans (G1 y).symm)⟩
    · rintro ⟨y, hy⟩
      exact ⟨g.negE y, by rw [hy, G1]⟩
  refine ⟨hd, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · have h1 := h.e (oldP z)
    rw [F1, hM.e_old ⟨z, hz⟩, G1, hM'.e_old ⟨_, hz'⟩] at h1
    exact oldN_inj h1
  · have h1 := h.angle (oldP z)
    have d1 : F.φ.D (oldP z).1 = f.φ.D z.1 := D_of_old hF _
    have d2 : ∀ y, G.φ.D (oldN y).1 = g.φ.D y.1 := fun y => D_of_old hG _
    rw [F1, hM.e_old ⟨z, hz⟩, hM'.angle ⟨_, hz'⟩, hM.angle ⟨z, hz⟩, d1, d2] at h1
    exact h1

include hδ' in
/-- An automorphism of `N` which is the identity on `v` and `u` is the identity. -/
theorem isMap_refl (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (hM : IsCore N M) {K : Iso (plus P hk hδ hv) (plus P hk hδ hv)} {L : Iso (plus P' hk hδ hu) (plus P' hk hδ hu)}
    (h : Matching.IsMap K L N N) (hK : ∀ y, K.φ.φ (old P hk hδ hv y) = old P hk hδ hv y) (hL : ∀ y, L.φ.φ (old P' hk hδ hu y) = old P' hk hδ hu y) : (∀ x, K.φ.φ x = x) ∧ ∀ x, L.φ.φ x = x := by
  have hid : ∀ (X : NodedSurface) (x : X.S), (NodedSurface.Iso.refl X).D x = ContinuousLinearMap.id ℝ E2 := fun X x => mfderiv_id
  constructor
  · refine eq_refl_of_dir hδ' nv K hK fun s => Or.inl ?_
    obtain ⟨y, hy⟩ := hM.e_cyl s
    have L1 : L.negE (oldN y) = oldN y := Subtype.ext (hL y.1)
    have K1 : K.posE (cylP s) = cylP s := N.e.injective (by rw [h.e, hy, L1])
    refine ⟨congrArg Subtype.val K1, ?_⟩
    obtain ⟨⟨x, w, hx, hw, h1⟩, -⟩ := angle_cylP N hy
    obtain ⟨ψ, hψ⟩ := u.dom.exists_isHolChart y.1
    have h2 := h.angle (cylP s)
    have d2 : L.φ.D (oldN y).1 = ContinuousLinearMap.id ℝ E2 := (D_of_old (f := NodedSurface.Iso.refl _) hL y.1).trans (hid _ _)
    have h3 : (x, w) ∈ N.angle (cylP s) := h1 ▸ (mem_crossAngle_iff hz hψ hx hw).2 ⟨hx, hw, rfl⟩
    rw [K1, hy, d2] at h2
    have h4 : (K.φ.D (cylP s).1 x, w) ∈ N.angle (cylP s) := h2 ▸ ⟨(x, w), h3, rfl⟩
    rw [h1, mem_crossAngle_iff hz hψ hx hw] at h4
    exact ⟨x, hx, add_right_cancel h4.2.2⟩
  · refine eq_refl_of_dir hδ' nu L hL fun s => Or.inr ?_
    obtain ⟨z, hz⟩ := hM.exists_oldP s
    have K1 : K.posE (oldP z) = oldP z := Subtype.ext (hK z.1)
    have L1 : L.negE (cylN s) = cylN s := by rw [← hz, ← h.e, K1]
    refine ⟨congrArg Subtype.val L1, ?_⟩
    obtain ⟨⟨w, x, hw, hx, h1⟩, -⟩ := angle_cylN N hz
    obtain ⟨ψ, hψ⟩ := v.dom.exists_isHolChart z.1
    have h2 := h.angle (oldP z)
    have d2 : K.φ.D (oldP z).1 = ContinuousLinearMap.id ℝ E2 := (D_of_old (f := NodedSurface.Iso.refl _) hK z.1).trans (hid _ _)
    have h3 : (w, x) ∈ N.angle (oldP z) := h1 ▸ (mem_crossAngle_iff hψ he hw hx).2 ⟨hw, hx, rfl⟩
    rw [K1, hz, d2] at h2
    have h4 : (w, L.φ.D (cylN s).1 x) ∈ N.angle (oldP z) := h2 ▸ ⟨(w, x), h3, rfl⟩
    rw [h1, mem_crossAngle_iff hψ he hw hx] at h4
    exact ⟨x, hx, add_left_cancel h4.2.2⟩

include hδ' in
/-- **The extension is unique.** -/
theorem isMap_unique (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (hM : IsCore N M) {F' : Iso (plus P hk hδ hv) (plus P₁ hk hδ hv')} {G' : Iso (plus P' hk hδ hu) (plus P₁' hk hδ hu')}
    (h : Matching.IsMap F G N N') (h' : Matching.IsMap F' G' N N') (hF : ∀ y, F.φ.φ (old P hk hδ hv y) = F'.φ.φ (old P hk hδ hv y))
    (hG : ∀ y, G.φ.φ (old P' hk hδ hu y) = G'.φ.φ (old P' hk hδ hu y)) : F = F' ∧ G = G' := by
  have e : ∀ {α β : Building H k δ} (F : Iso α β), F.trans F.symm = Iso.refl α := fun F => Iso.ext F.φ.self_trans_symm
  have hs : Matching.IsMap F'.symm G'.symm N' N := by
    refine (Matching.isMap_iff hk hδ hδ').2 ?_
    rw [← (Matching.isMap_iff hk hδ hδ').1 h', ← Matching.map_trans, e, e, Matching.map_refl]
  obtain ⟨h1, h2⟩ := isMap_refl hδ' nv nu hM (h.trans hs) (fun y => (congrArg F'.φ.symm.φ (hF y)).trans (F'.φ.symm_φ_apply _)) fun y => (congrArg G'.φ.symm.φ (hG y)).trans (G'.φ.symm_φ_apply _)
  have e2 : ∀ {α β : Building H k δ} {F F' : Iso α β}, (∀ x, (F.trans F'.symm).φ.φ x = x) → F = F' := fun {α β F F'} h => Iso.ext (NodedSurface.Iso.ext fun x =>
    ((F'.φ.φ_symm_apply _).symm.trans (congrArg F'.φ.φ (h x))))
  exact ⟨e2 h1, e2 h2⟩

end Parts

include hδ' in
/-- **The pairs of isomorphisms which map `N` to `N'` correspond to those which map `M` to `M'`.** -/
theorem card_isMap (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (nv' : ∀ x, ¬ v'.data.IsTrivialCyl x) (nu' : ∀ x, ¬ u'.data.IsTrivialCyl x) (hM : IsCore N M) (hM' : IsCore N' M') :
    Nat.card {p : Iso (plus P hk hδ hv) (plus P₁ hk hδ hv') × Iso (plus P' hk hδ hu) (plus P₁' hk hδ hu') // Matching.IsMap p.1 p.2 N N'} = Nat.card {p : Iso v v' × Iso u u' // IsPMap p.1 p.2 M M'} := by
  refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨(oldOf hδ' nv nv' p.1.1, oldOf hδ' nu nu' p.1.2), isPMap_of_isMap hM hM' p.2 (old_oldOf hδ' nv nv' _) (old_oldOf hδ' nu nu' _)⟩) ⟨fun p p' h => ?_, fun p => ?_⟩)
  · have h1 := congrArg (fun p => p.1.1) h
    have h2 := congrArg (fun p => p.1.2) h
    have h3 := isMap_unique hδ' nv nu hM p.2 p'.2 (fun y => by rw [old_oldOf hδ' nv nv', old_oldOf hδ' nv nv']; exact congrArg (fun f : Iso v v' => old P₁ hk hδ hv' (f.φ.φ y)) h1)
      fun y => by rw [old_oldOf hδ' nu nu', old_oldOf hδ' nu nu']; exact congrArg (fun f : Iso u u' => old P₁' hk hδ hu' (f.φ.φ y)) h2
    exact Subtype.ext (Prod.ext h3.1 h3.2)
  · obtain ⟨F, G, h1, h2, h3⟩ := exists_isMap_of_core hδ' hM hM' p.2
    refine ⟨⟨(F, G), h1⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact Iso.ext (NodedSurface.Iso.ext fun y => old_inj ((old_oldOf hδ' nv nv' F y).symm.trans (h2 y)))
    · exact Iso.ext (NodedSurface.Iso.ext fun y => old_inj ((old_oldOf hδ' nu nu' G y).symm.trans (h3 y)))

end Building

end SFT
