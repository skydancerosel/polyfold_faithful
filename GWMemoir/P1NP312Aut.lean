import GWMemoir.P1NP312Sig

/-!
# Isomorphisms between the objects of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69) and
Definition 3.9 (p. 70), for Theorem 1.12 with genus `0`, three marked points and `Q = ℙ¹ = S²`,
for the object map `p1nfObj` of the chart at a centre `u_c` of a stratum `D_{ij}`
(`GWMemoir.P1NFamObj`).

The domains of the objects have three marked points; the stabilization point `σ` of the main
sphere is forgotten.  An isomorphism of two objects is compatible with the maps, and the map of
an object takes the value `c₁` only at (the image of) `σ` (`GWMemoir.P1NP312Sig`).  So an
isomorphism maps `σ` to `σ`, and it is an isomorphism of the stabilized domains, with four
marked points: of `twoSpheres` over `a = 0` (`nodeU_iso_apply`: the identity) and of the glued
spheres `S_a → S_{a'}` over `a, a' ≠ 0` (`nodeSa_iso_eq`: `a = a'` and the identity).

## Main statements

* `p1np_iso0`, `p1np_isoSa`, `p1np_not_iso`: the three cases for the domains;
* `P1NPSig r`: for `‖x‖ < r`, `exp_{u₀}(η_x)` takes the value `e₁` on the main sphere only at
  `e₁`; **`p1np_exists_sigRad`**: it holds for some `r > 0`, for an atlas whose necks start at
  `s₀ ≥ 0`; `P1NPSig.mono`;
* **`p1np_aut`**: every automorphism of an object `p1nfObj s h x` is the identity, for a radius
  with `P1NPSig`;
* **`p1np_iso`**: an isomorphism `p1nfObj s h x → p1nfObj s h x'` forces equal gluing
  parameters `a = a'` and equal maps: `M_c ∘ exp_{u₀}(η) = M_c ∘ exp_{u₀}(η')` for `a = 0`, and
  equal glued maps on `S_a` for `a ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The domains -/

/-- **An isomorphism of the nodal domain compatible with two maps is the identity**, if the
second map takes the value of the first at the stabilization point `σ = e₁` on the main sphere
only at `σ`. -/
theorem p1np_iso0 (s : Fin 3) (f : (p1NDom0 s).Iso (p1NDom0 s)) {w w' : S22 → S2} {q : S2}
    (hcomm : ∀ z, w' (f.φ z) = w z) (hw : w (Sum.inl (pt 1)) = q)
    (hw' : ∀ z : S2, w' (Sum.inl z) = q → z = pt 1) (z : S22) : f.φ z = z := by
  have hm0 : f.φ (Sum.inl (pt 0) : S22) = (Sum.inl (pt 0) : S22) := by
    have := f.marked (p1NMain s)
    rwa [p1NDom0_marked_main] at this
  have hg0 : f.φ (Sum.inr (pt 0) : S22) = (Sum.inr (pt 0) : S22) := by
    have := f.marked (p1NGhost s 0)
    rwa [p1NDom0_marked_ghost0] at this
  have hg1 : f.φ (Sum.inr (pt 1) : S22) = (Sum.inr (pt 1) : S22) := by
    have := f.marked (p1NGhost s 1)
    rwa [p1NDom0_marked_ghost1] at this
  obtain ⟨y, hy⟩ := nodeU_mapsTo_inl (g := f.φ) f.φ.continuous hm0 (pt 1)
  have hy1 : y = pt 1 := hw' y (by rw [← hy]; exact (hcomm _).trans hw)
  rw [hy1] at hy
  let g : twoSpheres.Iso twoSpheres :=
    { φ := f.φ
      holo := f.holo
      marked := fun i => by
        fin_cases i
        · exact hm0
        · exact hy
        · exact hg0
        · exact hg1
      nodes := f.nodes }
  exact nodeU_iso_apply g z

/-- **An isomorphism `S_a → S_{a'}` of the glued domains compatible with two maps exists only
for `a = a'`, and it is the identity**, if the second map takes the value of the first at
`-e₂ = Ψ_a(σ)` only at `-e₂`. -/
theorem p1np_isoSa (s : Fin 3) {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0}
    {ha' : ‖a'‖ < 1 / 2} (f : (p1NDomSa s a ha0 ha).Iso (p1NDomSa s a' ha0' ha'))
    {w w' : S2 → S2} {q : S2} (hcomm : ∀ z, w' (f.φ z) = w z) (hw : w (-pt 2) = q)
    (hw' : ∀ y : S2, w' y = q → y = -pt 2) : a = a' ∧ ∀ z, f.φ z = z := by
  have hm : ∀ i, f.φ (nodeSa_marked a (p1NLab s i)) = nodeSa_marked a' (p1NLab s i) := f.marked
  have h1 : f.φ (-pt 2 : S2) = (-pt 2 : S2) := hw' _ ((hcomm _).trans hw)
  let g : (nodeSa_surf a ha0 ha).Iso (nodeSa_surf a' ha0' ha') :=
    { φ := f.φ
      holo := f.holo
      marked := fun l => by
        change f.φ (nodeSa_marked a l) = nodeSa_marked a' l
        fin_cases l
        · have := hm (p1NMain s)
          rwa [p1NLab_main] at this
        · exact h1
        · have := hm (p1NGhost s 0)
          rwa [p1NLab_ghost0] at this
        · have := hm (p1NGhost s 1)
          rwa [p1NLab_ghost1] at this
      nodes := f.nodes }
  exact nodeSa_iso_eq g

/-- **The nodal domain and a glued domain are not isomorphic**: only the first has a nodal
pair. -/
theorem p1np_not_iso (s : Fin 3) {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    (f : (p1NDom0 s).Iso (p1NDomSa s a ha0 ha)) : False := by
  have h := f.nodes
  have h1 : (p1NDomSa s a ha0 ha).nodes = ∅ := rfl
  have h2 : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ (p1NDom0 s).nodes := rfl
  rw [h1] at h
  exact Set.notMem_empty _ (h ▸ Set.mem_image_of_mem _ h2)

/-! ## 2. The value of the glued map at the image of the stabilization point -/

/-- **The glued map at the image `-e₂ = Ψ_a(σ)` of the stabilization point**:
`w(-e₂) = M_c(exp_{u₀}(η)(e₁, main))`. -/
theorem p1np_mapSa_sigma (L : LocalAddition E2 S2) {β : ℝ → ℝ} (hβ : IsCutoff β) (c : p1Conf3)
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (η : Section E2 twoSpheres) :
    p1NMapSa L c β a η (-pt 2) = p1NMap0 L c η (Sum.inl (pt 1)) := by
  have h3 : nodeSa_mob (nodeSa_c a) (pt 1) = -pt 2 := nodeSa_Psi_marked ha0 ha 1
  change p1Mob c (p1NGl β a (p1NPre L η) (nodeSa_mobInv (nodeSa_c a) (-pt 2))) = _
  rw [p1ng_mobInv_eq ha0 ha h3, p1NGl_of_far hβ a _ (Or.inr ?_)]
  · rfl
  · rw [p1np_norm_phi_pt1]
    have := p1ng_small_of p1nf_small ha0 ha
    linarith

/-! ## 3. The radius -/

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The stabilization point is determined by the maps of the chart of radius `r`**: for
`x ∈ E_{u₀}` with `‖x‖ < r`, `exp_{u₀}(η_x)` takes the value `e₁` on the main sphere only at
`e₁`. -/
def P1NPSig (r : ℝ) : Prop :=
  ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ z : S2,
    p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl z) = pt 1 → z = pt 1

variable {hA δ h0 hmono hD} in
lemma P1NPSig.mono {r r' : ℝ} (h : P1NPSig hA δ h0 hmono hD r) (hle : r' ≤ r) :
    P1NPSig hA δ h0 hmono hD r' := fun x hx => h x (hx.trans_le hle)

/-- **`P1NPSig` holds for a small radius**, for an atlas whose necks start at `s₀ ≥ 0`. -/
theorem p1np_exists_sigRad (hs0 : ∀ j, 0 ≤ A.s0 j) : ∃ r > 0, P1NPSig hA δ h0 hmono hD r := by
  obtain ⟨r, hr, h⟩ := p1np_exists_sig hA δ h0 hmono hs0
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨hc, -, hrep, hσ⟩ := p1NEta_spec hA δ h0 hmono hD x
  exact h _ x.1 hc hrep hx hσ

/-! ## 4. Automorphisms and isomorphisms of the objects -/

variable (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

variable {hA δ h0 hmono hD hG hσ hδ0 hβ}

section Obj

variable (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (hS : P1NPSig hA δ h0 hmono hD r)

lemma p1np_norm_lt (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) : ‖x.1.2‖ < r :=
  ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).2.2

include hS in
/-- The map over `a = 0` takes the value `c₁` on the main sphere only at `σ`. -/
lemma p1np_sig0 (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (z : S2)
    (hz : p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inl z) = p1Pt c 1) : z = pt 1 :=
  p1np_map0_sig (hS x.1.2 (p1np_norm_lt x)) c hz

include h hS hβ in
/-- The map over `a ≠ 0` takes the value `c₁` only at `-e₂ = Ψ_a(σ)`. -/
lemma p1np_sigSa (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) (y : S2)
    (hy : p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) y = p1Pt c 1) :
    y = -pt 2 := by
  obtain ⟨ζ, hN⟩ := (h.glu x.1.2 (p1np_norm_lt x)).neck
  exact p1np_mapSa_sig hβ hN ha0
    (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1)
    (hS x.1.2 (p1np_norm_lt x)) c hy

include hS in
/-- **Every automorphism of an object of the chart is the identity** (Proposition 3.12: the
isotropy of the chart is trivial), for a radius with `P1NPSig`. -/
theorem p1np_aut (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (g : (p1nfObj s h x).Iso (p1nfObj s h x)) : g = StableMap.Iso.refl _ := by
  by_cases ha0 : x.1.1 = 0
  · have key : ∀ α : StableMap omS2 3 3 (δ 0), α = p1NZeroObjO s h.zero le_rfl x.2 →
        ∀ g : α.Iso α, g = StableMap.Iso.refl _ := by
      rintro _ rfl g
      exact StableMap.Iso.ext fun z => p1np_iso0 s g.φ g.comm
        (p1NMap0_eta p1NLoc hA δ h0 hmono hD c x.1.2).1 (p1np_sig0 hS x) z
    exact key _ (p1nfObj_of_zero s h x ha0) g
  · have key : ∀ α : StableMap omS2 3 3 (δ 0),
        α = p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c h.glu x.2 ha0
          (p1ng_small_of p1nf_small ha0
            (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1)) s (δ 0) →
        ∀ g : α.Iso α, g = StableMap.Iso.refl _ := by
      rintro _ rfl g
      have ha := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1
      exact StableMap.Iso.ext fun z => (p1np_isoSa s (ha0 := ha0) (ha := ha) (ha0' := ha0)
        (ha' := ha) g.φ g.comm
        ((p1np_mapSa_sigma p1NLoc hβ c ha0 ha _).trans
          (p1NMap0_eta p1NLoc hA δ h0 hmono hD c x.1.2).1)
        (p1np_sigSa h hS x ha0)).2 z
    exact key _ (p1nfObj_of_ne s h x ha0) g

include hS in
/-- An isomorphism of two objects over `a = 0` forces equal maps. -/
lemma p1np_iso_zero (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (f : (p1NZeroObjO s h.zero le_rfl x.2).Iso (p1NZeroObjO s h.zero le_rfl x'.2)) :
    p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) =
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x'.1.2) := by
  have hid := p1np_iso0 s f.φ f.comm
    (p1NMap0_eta p1NLoc hA δ h0 hmono hD c x.1.2).1 (p1np_sig0 hS x')
  funext z
  have e : p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x'.1.2) (f.φ.φ z) =
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) z := f.comm z
  exact e.symm.trans (congrArg (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x'.1.2)) (hid z))

include hS in
/-- An isomorphism of two objects over `a, a' ≠ 0` forces `a = a'` and equal maps. -/
lemma p1np_iso_ne (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (ha0' : x'.1.1 ≠ 0)
    (f : (p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c h.glu x.2 ha0
          (p1ng_small_of p1nf_small ha0
            (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1)) s (δ 0)).Iso
        (p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c h.glu x'.2 ha0'
          (p1ng_small_of p1nf_small ha0'
            (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2).1)) s (δ 0))) :
    x.1.1 = x'.1.1 ∧ p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) =
      p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x'.1.2) := by
  have ha := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1
  have ha' := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2).1
  have hw : p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) (-pt 2) = p1Pt c 1 :=
    (p1np_mapSa_sigma p1NLoc hβ c ha0 ha _).trans
      (p1NMap0_eta p1NLoc hA δ h0 hmono hD c x.1.2).1
  have aux : ∀ φ : (p1NDomSa s x.1.1 ha0 ha).Iso (p1NDomSa s x'.1.1 ha0' ha'),
      (∀ z : S2, p1NMapSa p1NLoc c β x'.1.1 (p1NEta hA δ h0 hmono hD x'.1.2) (φ.φ z) =
        p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) z) →
      x.1.1 = x'.1.1 ∧ p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) =
        p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x'.1.2) := by
    intro φ hcomm
    obtain ⟨haa, hid⟩ := p1np_isoSa s φ hcomm hw (p1np_sigSa h hS x' ha0')
    refine ⟨haa, funext fun z => ?_⟩
    refine (hcomm z).symm.trans ((congrArg (p1NMapSa p1NLoc c β x'.1.1
      (p1NEta hA δ h0 hmono hD x'.1.2)) (hid z)).trans ?_)
    rw [haa]
  exact aux f.φ f.comm

include hS in
/-- **An isomorphism of two objects of the chart forces equal gluing parameters and equal
maps**: `a = a'`; for `a = 0` the maps `M_c ∘ exp_{u₀}(η)` on the nodal domain agree, and for
`a ≠ 0` the maps `M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` on `S_a` agree. -/
theorem p1np_iso (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (f : (p1nfObj s h x).Iso (p1nfObj s h x')) :
    x.1.1 = x'.1.1 ∧
      (x.1.1 = 0 → p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) =
        p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x'.1.2)) ∧
      (x.1.1 ≠ 0 → p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) =
        p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x'.1.2)) := by
  by_cases ha0 : x.1.1 = 0 <;> by_cases ha0' : x'.1.1 = 0
  · have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1NZeroObjO s h.zero le_rfl x.2 →
        α' = p1NZeroObjO s h.zero le_rfl x'.2 → α.Iso α' →
        p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) =
          p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x'.1.2) := by
      rintro _ _ rfl rfl f
      exact p1np_iso_zero s h hS x x' f
    exact ⟨ha0.trans ha0'.symm,
      fun _ => key _ _ (p1nfObj_of_zero s h x ha0) (p1nfObj_of_zero s h x' ha0') f,
      fun hne => absurd ha0 hne⟩
  · exfalso
    have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1NZeroObjO s h.zero le_rfl x.2 →
        α' = p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c h.glu x'.2 ha0'
          (p1ng_small_of p1nf_small ha0'
            (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2).1)) s (δ 0) →
        α.Iso α' → False := by
      rintro _ _ rfl rfl f
      exact p1np_not_iso s (ha0 := ha0')
        (ha := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2).1) f.φ
    exact key _ _ (p1nfObj_of_zero s h x ha0) (p1nfObj_of_ne s h x' ha0') f
  · exfalso
    have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1NZeroObjO s h.zero le_rfl x'.2 →
        α' = p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c h.glu x.2 ha0
          (p1ng_small_of p1nf_small ha0
            (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1)) s (δ 0) →
        α.Iso α' → False := by
      rintro _ _ rfl rfl f
      exact p1np_not_iso s (ha0 := ha0)
        (ha := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1) f.φ
    exact key _ _ (p1nfObj_of_zero s h x' ha0') (p1nfObj_of_ne s h x ha0) f.symm
  · have key : ∀ α α' : StableMap omS2 3 3 (δ 0),
        α = p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c h.glu x.2 ha0
          (p1ng_small_of p1nf_small ha0
            (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1)) s (δ 0) →
        α' = p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c h.glu x'.2 ha0'
          (p1ng_small_of p1nf_small ha0'
            (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2).1)) s (δ 0) →
        α.Iso α' → x.1.1 = x'.1.1 ∧
          p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) =
            p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x'.1.2) := by
      rintro _ _ rfl rfl f
      exact p1np_iso_ne s h hS x x' ha0 ha0' f
    obtain ⟨haa, hm⟩ := key _ _ (p1nfObj_of_ne s h x ha0) (p1nfObj_of_ne s h x' ha0') f
    exact ⟨haa, fun h0' => absurd h0' ha0, fun _ => hm⟩

end Obj

end GWMemoir
