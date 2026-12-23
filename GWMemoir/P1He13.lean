import GWMemoir.P1He12
import GWMemoir.P1Hd1

/-!
# The target maps between two twisted families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.  For two families
of maps `y ↦ M_{c(y)}(u(y))`, `y ↦ M_{c'(y)}(u'(y))` and a domain map `M_κ` the target map of the
transition is `M_{c'(y)}⁻¹ ∘ M_{c(M_κ y)}` (`p1hdG c c' cf κ y`).  It satisfies the hypotheses of
the transition maps between nodal charts:

* `p1he_ev_mob`, `p1he_near_mob`: a family `c` constant near `M_{κ₀} z` is constant near `z` along
  all domain maps `M_κ`, `κ` near `κ₀`;
* **`p1he_near_hdG`**: `P1heNear` for two spheres with one node;
* **`p1he_ccNear_hdG`**: `P1heCcNear` for the chain of three spheres;
* `p1he_near_const`, `p1he_ccNear_const`: one smooth map `g` is such a family;
* **`p1he_hdG_iff`**: the relation with the target map `p1hdG` is the equality of the twisted maps.
-/

set_option maxSynthPendingDepth 3

open scoped ContDiff Topology Manifold
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. One map -/

section Const

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

lemma p1he_const_smooth {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) (κ : Q) (y w : S2) :
    ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Q × S2 × S2 => g q.2.2) (κ, y, w) :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (κ, y, w) (hg w)
    (contMDiffAt_snd.comp (κ, y, w) contMDiffAt_snd)

/-- **One smooth map** is a family of target maps. -/
theorem p1he_near_const {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) :
    P1heNear (Q := Q) g (fun _ _ => g) (fun _ _ => g) univ where
  g_smooth := hg
  isOpen := isOpen_univ
  main_smooth κ _ y w := p1he_const_smooth hg κ y w
  ghost_smooth κ _ y w := p1he_const_smooth hg κ y w
  near := Eventually.of_forall fun _ _ _ _ => ⟨rfl, rfl⟩

/-- One smooth map is a family of target maps on the chain. -/
theorem p1he_ccNear_const {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) :
    P1heCcNear (Q := Q) g g (fun _ _ => g) (fun _ _ => g) (fun _ _ => g) univ where
  g₁_smooth := hg
  g₂_smooth := hg
  isOpen := isOpen_univ
  A_smooth κ _ y w := p1he_const_smooth hg κ y w
  B_smooth κ _ y w := p1he_const_smooth hg κ y w
  C_smooth κ _ y w := p1he_const_smooth hg κ y w
  near₁ := Eventually.of_forall fun _ _ _ _ => ⟨rfl, rfl⟩
  near₂ := Eventually.of_forall fun _ _ _ _ => ⟨rfl, rfl⟩

end Const

/-! ## 2. The change of the target between two families -/

section Change

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa]

/-- The Möbius map of a triple is smooth. -/
lemma p1he_mob_smooth (c : p1Conf3) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1Mob c) := fun _ =>
  p1hd_mob_smoothAt contMDiffAt_const contMDiffAt_id

/-- **A property which holds near `M_{κ₀} z` holds along the domain maps `M_κ` near `z`**, for all
`κ` near `κ₀`. -/
theorem p1he_ev_mob {cf : Pa → p1Conf3} {κ₀ : Pa} (hcf : ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ₀)
    {z z' : S2} (hz : p1Mob (cf κ₀) z = z') {p : S2 → Prop} (hp : ∀ᶠ y in 𝓝 z', p y) :
    ∃ N : Set Pa, IsOpen N ∧ κ₀ ∈ N ∧ ∀ᶠ y in 𝓝 z, ∀ κ ∈ N, p (p1Mob (cf κ) y) := by
  have hct : ContinuousAt (fun q : Pa × S2 => p1Mob (cf q.1) q.2) (κ₀, z) := by
    have h1 : ContinuousAt (fun q : Pa × S2 => (cf q.1, q.2)) (κ₀, z) :=
      (ContinuousAt.comp (f := Prod.fst) (x := (κ₀, z)) hcf.continuousAt continuousAt_fst).prodMk
        continuousAt_snd
    exact ContinuousAt.comp (f := fun q : Pa × S2 => (cf q.1, q.2)) (x := (κ₀, z))
      (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2) contMDiff_p1Mob.continuous.continuousAt h1
  have h : ∀ᶠ q in 𝓝 (κ₀, z), p (p1Mob (cf q.1) q.2) := hct.eventually (p := p) (by
    change ∀ᶠ y in 𝓝 (p1Mob (cf κ₀) z), p y
    rw [hz]; exact hp)
  rw [nhds_prod_eq] at h
  obtain ⟨p, hp, r, hr, hpr⟩ := eventually_prod_iff.1 h
  obtain ⟨N, hNp, hN, hκ⟩ := mem_nhds_iff.1 hp
  exact ⟨N, hN, hκ, hr.mono fun y hy κ hκ' => hpr (hNp hκ') hy⟩

/-- **A family `c` constant near `M_{κ₀} z` is constant near `z` along the domain maps `M_κ`**,
for all `κ` near `κ₀`. -/
theorem p1he_near_mob {c : S2 → p1Conf3} {cf : Pa → p1Conf3} {κ₀ : Pa}
    (hcf : ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ₀) {z z' : S2} (hz : p1Mob (cf κ₀) z = z')
    {c₀ : p1Conf3} (hc : ∀ᶠ y in 𝓝 z', c y = c₀) :
    ∃ N : Set Pa, IsOpen N ∧ κ₀ ∈ N ∧ ∀ᶠ y in 𝓝 z, ∀ κ ∈ N, c (p1Mob (cf κ) y) = c₀ :=
  p1he_ev_mob hcf hz hc

/-- **The change of the target between two families on two spheres with one node.**  `c, d` are the
families of the source on the two spheres, `c', d'` those of the target, constant with the values
`c₀`, `c₀'` near the node; the domain maps `M_{cf κ}`, `M_{cg κ}` keep the node at `κ₀`. -/
theorem p1he_near_hdG {c d c' d' : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c)
    (hd : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ d) (hc' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c')
    (hd' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ d') {c₀ c₀' : p1Conf3}
    (hcn : ∀ᶠ y in 𝓝 (pt 2 : S2), c y = c₀) (hdn : ∀ᶠ y in 𝓝 (pt 2 : S2), d y = c₀)
    (hcn' : ∀ᶠ y in 𝓝 (pt 2 : S2), c' y = c₀') (hdn' : ∀ᶠ y in 𝓝 (pt 2 : S2), d' y = c₀')
    {Λ : Set Pa} (hΛ : IsOpen Λ) {cf cg : Pa → p1Conf3}
    (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
    (hcg : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ)
    (hf : p1Mob (cf κ₀) (pt 2) = pt 2) (hg : p1Mob (cg κ₀) (pt 2) = pt 2) :
    ∃ Λ' : Set Pa, Λ' ⊆ Λ ∧ κ₀ ∈ Λ' ∧
      P1heNear (p1Mob (p1hdMul (p1hdInv c₀') c₀)) (p1hdG c c' cf) (p1hdG d d' cg) Λ' := by
  obtain ⟨N₁, hN₁, h₁, e₁⟩ := p1he_near_mob (hcf κ₀ hκ₀) hf hcn
  obtain ⟨N₂, hN₂, h₂, e₂⟩ := p1he_near_mob (hcg κ₀ hκ₀) hg hdn
  refine ⟨Λ ∩ (N₁ ∩ N₂), inter_subset_left, ⟨hκ₀, h₁, h₂⟩, p1he_mob_smooth _,
    hΛ.inter (hN₁.inter hN₂), p1hdG_smooth hc hc' fun κ hκ => hcf κ hκ.1,
    p1hdG_smooth hd hd' fun κ hκ => hcg κ hκ.1, ?_⟩
  filter_upwards [e₁, e₂, hcn', hdn'] with y a₁ a₂ a₃ a₄ κ hκ w
  exact ⟨p1hdG_near (a₁ κ hκ.2.1) a₃ w, p1hdG_near (a₂ κ hκ.2.2) a₄ w⟩

/-- **The change of the target between two families on the chain `A – B – C`**, with the values
`c₁`, `c₁'` near the node `A ∼ B` and `c₂`, `c₂'` near the node `B ∼ C`. -/
theorem p1he_ccNear_hdG {cA cB cC cA' cB' cC' : S2 → p1Conf3}
    (hA : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cA) (hB : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cB)
    (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cC) (hA' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cA')
    (hB' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cB') (hC' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cC')
    {c₁ c₂ c₁' c₂' : p1Conf3}
    (nA : ∀ᶠ y in 𝓝 (pt 2 : S2), cA y = c₁) (nB : ∀ᶠ y in 𝓝 (pt 2 : S2), cB y = c₁)
    (nB₂ : ∀ᶠ y in 𝓝 (-pt 2 : S2), cB y = c₂) (nC : ∀ᶠ y in 𝓝 (pt 2 : S2), cC y = c₂)
    (nA' : ∀ᶠ y in 𝓝 (pt 2 : S2), cA' y = c₁') (nB' : ∀ᶠ y in 𝓝 (pt 2 : S2), cB' y = c₁')
    (nB₂' : ∀ᶠ y in 𝓝 (-pt 2 : S2), cB' y = c₂') (nC' : ∀ᶠ y in 𝓝 (pt 2 : S2), cC' y = c₂')
    {Λ : Set Pa} (hΛ : IsOpen Λ) {dA dB dC : Pa → p1Conf3}
    (sA : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ dA κ)
    (sB : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ dB κ)
    (sC : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ dC κ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ)
    (fA : p1Mob (dA κ₀) (pt 2) = pt 2) (fB : p1Mob (dB κ₀) (pt 2) = pt 2)
    (fB₂ : p1Mob (dB κ₀) (-pt 2) = -pt 2) (fC : p1Mob (dC κ₀) (pt 2) = pt 2) :
    ∃ Λ' : Set Pa, Λ' ⊆ Λ ∧ κ₀ ∈ Λ' ∧
      P1heCcNear (p1Mob (p1hdMul (p1hdInv c₁') c₁)) (p1Mob (p1hdMul (p1hdInv c₂') c₂))
        (p1hdG cA cA' dA) (p1hdG cB cB' dB) (p1hdG cC cC' dC) Λ' := by
  obtain ⟨N₁, hN₁, h₁, e₁⟩ := p1he_near_mob (sA κ₀ hκ₀) fA nA
  obtain ⟨N₂, hN₂, h₂, e₂⟩ := p1he_near_mob (sB κ₀ hκ₀) fB nB
  obtain ⟨N₃, hN₃, h₃, e₃⟩ := p1he_near_mob (sB κ₀ hκ₀) fB₂ nB₂
  obtain ⟨N₄, hN₄, h₄, e₄⟩ := p1he_near_mob (sC κ₀ hκ₀) fC nC
  have hR : Tendsto gwIso_R (𝓝 (pt 2 : S2)) (𝓝 (-pt 2)) := by
    have h := (gwIso_R.continuous.tendsto (pt 2 : S2))
    rwa [gwIso_R_pt2] at h
  refine ⟨Λ ∩ ((N₁ ∩ N₂) ∩ (N₃ ∩ N₄)), inter_subset_left, ⟨hκ₀, ⟨h₁, h₂⟩, h₃, h₄⟩,
    p1he_mob_smooth _, p1he_mob_smooth _,
    hΛ.inter ((hN₁.inter hN₂).inter (hN₃.inter hN₄)), p1hdG_smooth hA hA' fun κ hκ => sA κ hκ.1,
    p1hdG_smooth hB hB' fun κ hκ => sB κ hκ.1, p1hdG_smooth hC hC' fun κ hκ => sC κ hκ.1, ?_, ?_⟩
  · filter_upwards [e₁, e₂, nA', nB'] with y a₁ a₂ a₃ a₄ κ hκ w
    exact ⟨p1hdG_near (a₁ κ hκ.2.1.1) a₃ w, p1hdG_near (a₂ κ hκ.2.1.2) a₄ w⟩
  · filter_upwards [hR.eventually e₃, e₄, hR.eventually nB₂', nC'] with y a₁ a₂ a₃ a₄ κ hκ w
    exact ⟨p1hdG_near (a₁ κ hκ.2.2.1) a₃ w, p1hdG_near (a₂ κ hκ.2.2.2) a₄ w⟩

omit [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] in
/-- **The relation with the target map `p1hdG` is the equality of the two twisted maps.** -/
theorem p1he_hdG_iff {c c' : S2 → p1Conf3} {cf : Pa → p1Conf3} {κ : Pa} {y v w : S2} :
    v = p1hdG c c' cf κ y w ↔ p1Mob (c' y) v = p1Mob (c (p1Mob (cf κ) y)) w := by
  rw [p1hdG]
  exact ⟨fun h => by rw [h, p1Mob_p1MobInv], fun h => by rw [← h, p1MobInv_p1Mob]⟩

end Change

end GWMemoir
