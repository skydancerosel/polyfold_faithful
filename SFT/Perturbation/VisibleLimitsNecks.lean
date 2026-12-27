import SFT.Perturbation.VisibleLimitsCount

/-!
# Visible limits, 6: convergence in the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.2.

Let `φ_n` be isomorphisms between two degenerating families of surfaces which converge off a finite set, to a bijection `e`. Then `e` is an isomorphism of noded surfaces, and the necks at the node `x` are mapped into the necks at `e(x)`. This follows from the theorem on limits of isomorphisms with
`u' ∘ φ_n = u` in the memoir: the maps `u`, which do not commute with `φ_n`, are composed with a map which is `0` at the values at the finite set and separates the other values; then they converge also along `φ_n`.

* `collapse`: a map into a product of lines which is `0` on a finite set `K` and separates the points off `K` from all other points.
* `stableWith_collapse`: stability by components is preserved.
* **`exists_limit_of_regular`**: the convergence in the necks.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-! ## 1. The map which collapses a finite set -/

section Collapse

variable {P : Type*} [TopologicalSpace P]

/-- **The continuous functions which vanish on `K`**, as one map. -/
def collapse (K : Set P) (p : P) : {f : P → ℝ // Continuous f ∧ ∀ k ∈ K, f k = 0} → ℝ := fun f => f.1 p

theorem continuous_collapse (K : Set P) : Continuous (collapse K) := continuous_pi fun f => f.2.1

theorem collapse_of_mem {K : Set P} {p : P} (hp : p ∈ K) : collapse K p = 0 := funext fun f => f.2.2 p hp

theorem collapse_ne (hP : ∀ p q : P, p ≠ q → ∃ f : P → ℝ, Continuous f ∧ f p ≠ f q) {K : Set P} (hK : K.Finite) {p q : P} (hp : p ∉ K) (hpq : p ≠ q) : collapse K p ≠ collapse K q := by
  classical
  have h1 : ∀ k : P, ∃ f : P → ℝ, Continuous f ∧ (p ≠ k → f p ≠ 0) ∧ f k = 0 := fun k => by
    by_cases h : p = k
    · exact ⟨0, continuous_const, fun h' => absurd h h', rfl⟩
    · obtain ⟨f, hf, h2⟩ := hP p k h
      exact ⟨fun x => f x - f k, hf.sub continuous_const, fun _ => sub_ne_zero.2 h2, sub_self _⟩
  choose f h2 h3 h4 using h1
  let g : P → ℝ := fun x => ∏ k ∈ insert q hK.toFinset, f k x
  have h5 : ∀ k ∈ insert q hK.toFinset, g k = 0 := fun k hk => Finset.prod_eq_zero hk (h4 k)
  intro hcon
  have h6 := congrFun hcon ⟨g, continuous_finsetProd _ fun k _ => h2 k, fun k hk => h5 k (Finset.mem_insert_of_mem (hK.mem_toFinset.2 hk))⟩
  change g p = g q at h6
  rw [h5 q (Finset.mem_insert_self _ _)] at h6
  refine Finset.prod_ne_zero_iff.2 (fun k hk => h3 k ?_) h6
  rintro rfl
  rcases Finset.mem_insert.1 hk with h | h
  · exact hpq h
  · exact hp (hK.mem_toFinset.1 h)

/-- **Stability by components is preserved** by `collapse K`: a map which is not constant on a component takes infinitely many values. -/
theorem stableWith_collapse {m : ℕ} {X : NodalSurface m} (hP : ∀ p q : P, p ≠ q → ∃ f : P → ℝ, Continuous f ∧ f p ≠ f q) {u : X.S → P} (hu : Continuous u) (h : StableWith X u) {K : Set P} (hK : K.Finite) :
    StableWith X fun x => collapse K (u x) := by
  intro p hp
  obtain ⟨y, hy, hne⟩ := h p hp
  obtain ⟨f, hf, h1⟩ := hP _ _ hne
  have hc : IsPreconnected (connectedComponent p) := isPreconnected_connectedComponent
  -- a value which does not belong to `K`
  have h2 : ∃ z ∈ connectedComponent p, u z ∉ K := by
    by_contra hcon
    push Not at hcon
    have h3 : ((f ∘ u) '' connectedComponent p).Finite := (hK.image f).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hcon z hz, rfl⟩)
    exact (hc.image (f ∘ u) (hf.comp hu).continuousOn).infinite_of_nontrivial ⟨_, ⟨y, hy, rfl⟩, _, ⟨p, mem_connectedComponent, rfl⟩, h1⟩ h3
  obtain ⟨z, hz, hzK⟩ := h2
  by_contra hcon
  push Not at hcon
  have h5 : ∀ w ∈ connectedComponent p, u w = u z := fun w hw => by
    by_contra h6
    exact collapse_ne hP hK hzK (Ne.symm h6) ((hcon z hz).trans (hcon w hw).symm)
  exact hne ((h5 y hy).trans (h5 p mem_connectedComponent).symm)

/-- The values of the level functions and of the functions of the loops are separated by continuous functions. -/
theorem separated_prod {A B : Type*} (p q : (A → ℝ) × (B → ℝ)) (h : p ≠ q) : ∃ f : (A → ℝ) × (B → ℝ) → ℝ, Continuous f ∧ f p ≠ f q := by
  by_cases h1 : p.1 = q.1
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 fun h2 : p.2 = q.2 => h (Prod.ext h1 h2)
    exact ⟨fun x => x.2 b, (continuous_apply b).comp continuous_snd, hb⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 h1
    exact ⟨fun x => x.1 a, (continuous_apply a).comp continuous_fst, ha⟩

end Collapse

/-! ## 2. The necks -/

/-- **Convergence in the necks**: isomorphisms `φ_n` which converge at the points of `R`, the complement of a finite set, to a bijection `e`. -/
theorem exists_limit_of_regular {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ} {X X' : NodalSurface m} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'} {Y Y' : ι → NodalSurface m}
    {Φ : Degeneration 𝒰 𝒟 Y} {Φ' : Degeneration 𝒰 𝒟' Y'} (φ : ∀ n, (Y n).Iso (Y' n)) {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']
    (hP : ∀ p q : P, p ≠ q → ∃ f : P → ℝ, Continuous f ∧ f p ≠ f q) (hP' : ∀ p q : P', p ≠ q → ∃ f : P' → ℝ, Continuous f ∧ f p ≠ f q)
    {U : ∀ n, (Y n).S → P} {u : X.S → P} {U' : ∀ n, (Y' n).S → P'} {u' : X'.S → P'} (hM : MapsTend Φ U u) (hM' : MapsTend Φ' U' u') (hst : StableWith X u) (hst' : StableWith X' u')
    {R : Set X.S} {R' : Set X'.S} (hR : Rᶜ.Finite) (hR' : R'ᶜ.Finite) (hn : ∀ x ∈ General.nodalPts X, x ∉ R) (hn' : ∀ x ∈ General.nodalPts X', x ∉ R')
    (e : X.S ≃ₜ X'.S) (he : ∀ q, e q ∈ R' ↔ q ∈ R) (hl : ∀ q ∈ R, ∀ t, Φ.Lim t q → Φ'.Lim (fun n => (φ n).φ (t n)) (e q)) (hl' : ∀ q ∈ R, ∀ t', Φ'.Lim t' (e q) → Φ.Lim (fun n => (φ n).symm.φ (t' n)) q) :
    ∃ φ₀ : X.Iso X', (∀ q, φ₀.φ q = e q) ∧ (∀ t q, Φ.Lim t q → Φ'.Lim (fun n => (φ n).φ (t n)) (φ₀.φ q)) ∧
      ∀ δ > 0, δ ≤ 1 → ∃ ρ > 0, ρ < 1 ∧ ∀ x : General.nodalPts X, ∃ x' : General.nodalPts X', φ₀.φ x.1 = x'.1 ∧ ∀ᶠ n in 𝒰, MapsTo (φ n).φ (Φ.neckNbhd x ρ n) (Φ'.neckNbhd x' δ n) := by
  set K : Set P := u '' Rᶜ with hK
  set K' : Set P' := u' '' R'ᶜ with hK'
  have e1 : ∀ n x, (φ n).symm.φ ((φ n).φ x) = x := fun n x => (φ n).φ.symm_apply_apply x
  have e2 : ∀ n x, (φ n).φ ((φ n).symm.φ x) = x := fun n x => (φ n).φ.apply_symm_apply x
  -- sequences which converge to a point outside of `R` or escape
  have far : ∀ t, (∀ q ∈ R, ¬ Φ.Lim t q) → Tendsto (fun n => collapse K (U n (t n))) 𝒰 (𝓝 0) := fun t ht => by
    rcases Φ.lim_or_esc' t with ⟨q, hq⟩ | ⟨x, hx⟩
    · have hqR : q ∉ R := fun h => ht q h hq
      have h1 := ((continuous_collapse K).tendsto _).comp (hM.lim t q hq)
      rwa [show collapse K (u q) = 0 from collapse_of_mem ⟨q, hqR, rfl⟩] at h1
    · have h1 := ((continuous_collapse K).tendsto _).comp (hM.esc t x hx)
      rwa [show collapse K (u x.1) = 0 from collapse_of_mem ⟨x.1, hn _ x.2, rfl⟩] at h1
  have far' : ∀ t, (∀ q ∈ R', ¬ Φ'.Lim t q) → Tendsto (fun n => collapse K' (U' n (t n))) 𝒰 (𝓝 0) := fun t ht => by
    rcases Φ'.lim_or_esc' t with ⟨q, hq⟩ | ⟨x, hx⟩
    · have hqR : q ∉ R' := fun h => ht q h hq
      have h1 := ((continuous_collapse K').tendsto _).comp (hM'.lim t q hq)
      rwa [show collapse K' (u' q) = 0 from collapse_of_mem ⟨q, hqR, rfl⟩] at h1
    · have h1 := ((continuous_collapse K').tendsto _).comp (hM'.esc t x hx)
      rwa [show collapse K' (u' x.1) = 0 from collapse_of_mem ⟨x.1, hn' _ x.2, rfl⟩] at h1
  have imF : ∀ t, (∀ q ∈ R, ¬ Φ.Lim t q) → ∀ q' ∈ R', ¬ Φ'.Lim (fun n => (φ n).φ (t n)) q' := fun t ht q' hq' h => by
    obtain ⟨q, rfl⟩ := e.surjective q'
    have h1 := hl' q ((he q).1 hq') _ h
    simp only [e1] at h1
    exact ht q ((he q).1 hq') h1
  have imF' : ∀ t', (∀ q ∈ R', ¬ Φ'.Lim t' q) → ∀ q ∈ R, ¬ Φ.Lim (fun n => (φ n).symm.φ (t' n)) q := fun t' ht q hq h => by
    have h1 := hl q hq _ h
    simp only [e2] at h1
    exact ht _ ((he q).2 hq) h1
  have nl : ∀ {t} {q}, q ∉ R → Φ.Lim t q → ∀ q₂ ∈ R, ¬ Φ.Lim t q₂ := fun hq h q₂ hq₂ h' => hq (Φ.lim_unique h h' ▸ hq₂)
  have nl' : ∀ {t} {q}, q ∉ R' → Φ'.Lim t q → ∀ q₂ ∈ R', ¬ Φ'.Lim t q₂ := fun hq h q₂ hq₂ h' => hq (Φ'.lim_unique h h' ▸ hq₂)
  let D : IsoData Φ Φ' (fun n t => (collapse K (U n t), collapse K' (U' n ((φ n).φ t)))) (fun q => (collapse K (u q), collapse K' (u' (e q))))
      (fun n t' => (collapse K (U n ((φ n).symm.φ t')), collapse K' (U' n t'))) (fun q' => (collapse K (u (e.symm q')), collapse K' (u' q'))) :=
    { φ := φ
      comm := Eventually.of_forall fun n t => by simp only [e1]
      maps :=
        { cont := ((continuous_collapse K).comp hM.cont).prodMk (((continuous_collapse K').comp hM'.cont).comp e.continuous)
          lim := fun t q ht => by
            refine (((continuous_collapse K).tendsto _).comp (hM.lim t q ht)).prodMk_nhds ?_
            by_cases hq : q ∈ R
            · exact ((continuous_collapse K').tendsto _).comp (hM'.lim _ _ (hl q hq t ht))
            · rw [collapse_of_mem (K := K') ⟨e q, fun h => hq ((he q).1 h), rfl⟩]
              exact far' _ (imF t (nl hq ht))
          esc := fun t x hx => by
            refine (((continuous_collapse K).tendsto _).comp (hM.esc t x hx)).prodMk_nhds ?_
            rw [collapse_of_mem (K := K') ⟨e x.1, fun h => hn _ x.2 ((he _).1 h), rfl⟩]
            exact far' _ (imF t fun q _ h => Φ.not_esc h x hx) }
      maps' :=
        { cont := (((continuous_collapse K).comp hM.cont).comp e.symm.continuous).prodMk ((continuous_collapse K').comp hM'.cont)
          lim := fun t q' ht => by
            refine Tendsto.prodMk_nhds ?_ (((continuous_collapse K').tendsto _).comp (hM'.lim t q' ht))
            obtain ⟨q, rfl⟩ := e.surjective q'
            rw [e.symm_apply_apply]
            by_cases hq : q ∈ R
            · exact ((continuous_collapse K).tendsto _).comp (hM.lim _ _ (hl' q hq t ht))
            · rw [collapse_of_mem (K := K) ⟨q, hq, rfl⟩]
              exact far _ (imF' t (nl' (fun h => hq ((he q).1 h)) ht))
          esc := fun t x hx => by
            refine Tendsto.prodMk_nhds ?_ (((continuous_collapse K').tendsto _).comp (hM'.esc t x hx))
            rw [collapse_of_mem (K := K) ⟨e.symm x.1, fun h => hn' _ x.2 (by rw [← e.apply_symm_apply x.1]; exact (he _).2 h), rfl⟩]
            exact far _ (imF' t fun q _ h => Φ'.not_esc h x hx) }
      stable := fun p hp => by
        obtain ⟨y, hy, h1⟩ := stableWith_collapse hP hM.cont hst (hR.image u) p hp
        exact ⟨y, hy, fun h => h1 (congrArg Prod.fst h)⟩
      stable' := fun p hp => by
        obtain ⟨y, hy, h1⟩ := stableWith_collapse hP' hM'.cont hst' (hR'.image u') p hp
        exact ⟨y, hy, fun h => h1 (congrArg Prod.snd h)⟩ }
  obtain ⟨φ₀, -, h2, h3⟩ := D.exists_limit_iso
  refine ⟨φ₀, fun q => ?_, h2, h3⟩
  have h4 : ∀ q ∈ R, φ₀.φ q = e q := fun q hq => by
    have h5 := Φ.lim_coord_self (fun h => hn q h hq)
    exact Φ'.lim_unique (h2 _ q h5) (hl q hq _ h5)
  have h6 : Dense R := by
    refine dense_iff_closure_eq.2 (eq_univ_of_forall fun q => ?_)
    have h7 : (𝓝[≠] q).NeBot := neBot_punctured (X := X) q
    refine mem_closure_iff_frequently.2 ?_
    have h8 : ∀ᶠ y in 𝓝[≠] q, y ∈ R := by
      have h9 : (Rᶜ \ {q})ᶜ ∈ 𝓝 q := (hR.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [nhdsWithin_le_nhds h9, self_mem_nhdsWithin] with y a b
      by_contra h; exact a ⟨h, b⟩
    exact h8.frequently.filter_mono nhdsWithin_le_nhds
  exact congrFun (Continuous.ext_on h6 φ₀.φ.continuous e.continuous h4) q

end SFT
