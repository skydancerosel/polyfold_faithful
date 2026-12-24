import GWMemoir.General.GoodFamilyLimits
import GWMemoir.General.GoodFamilyFull

/-!
# Sequences of isomorphisms: subsequences and rigidity (Memoir Lemma 3.4)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.4, Appendix 5.2, and the proof
of Theorem 3.22 (pp. 80–83).

* `IsoConv.exists_countable`: the convergence `f_n → f₀` is given by countably many conditions.
* **`ConvergentFamily.exists_subseq`**: Lemma 3.4 for sequences: isomorphisms
  `φ_n : S_{c_n} → S'_{c'_n}`, `n ∈ ℕ`, with `U'_n ∘ φ_n = U_n` between surfaces with maps which
  converge to `(S_c, u)` and `(S'_{c'}, u')` have a subsequence which converges to an isomorphism
  `φ₀` with `u' ∘ φ₀ = u`; **`GoodData.exists_subseq_iso`** for good families.
* **`IsoData.tendsto_iteratedDeriv`**: in holomorphic coordinates all derivatives converge.
* **`eventually_eq_of_tendsto`**: isomorphisms in a finite set which converge pointwise are
  eventually constant; `eventually_eq_of_tendsto_stableMap` for isomorphisms of stable maps.
* **`GoodData.eventually_eq_of_famIso`**: if the canonical isomorphisms `(g_n)_{a_n} : α_{q_n} → α_{g_n ∗ q_n}`,
  `q_n → 0`, converge to `g₀`, then `g_n = g₀` for large `n`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {ι : Type} {m : ℕ} {X X' : NodalSurface m}

/-! ## 1. Subsequences -/

section Subsequences

variable {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'}

/-- **The convergence of maps between glued surfaces is given by countably many conditions.** -/
theorem IsoConv.exists_countable {l : Filter ι} {cc : ι → PlumbingPar X} {cc' : ι → PlumbingPar X'}
    {c : PlumbingPar X} {c' : PlumbingPar X'} {f : ∀ n, 𝒟.Glued (cc n) → 𝒟'.Glued (cc' n)}
    {f₀ : 𝒟.Glued c → 𝒟'.Glued c'} (h : IsoConv l 𝒟 𝒟' cc cc' c c' f f₀) :
    ∃ S : ℕ → Set ι, (∀ j, S j ∈ l) ∧
      ∀ l' : Filter ι, (∀ j, S j ∈ l') → IsoConv l' 𝒟 𝒟' cc cc' c c' f f₀ := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact E2 X.S
  have := ChartedSpace.secondCountable_of_sigmaCompact E2 X'.S
  have hb := TopologicalSpace.isBasis_countableBasis X.S
  have hb' := TopologicalSpace.isBasis_countableBasis X'.S
  choose ρ hρ hneck using fun i : ℕ => h.neck (1 / ((i : ℝ) + 1)) (by positivity)
  choose x' h0' hx' hS using hneck
  let T : Set X.S → Set X'.S → Set ι := fun W V =>
    {n | ∀ y ∈ W, ∃ y' ∈ V, f n (𝒟.proj (cc n) y) = 𝒟'.proj (cc' n) y'}
  let N : ℕ → Set ι := fun i => {n | ∀ x, ∀ h0 : c.at' x = 0,
    MapsTo (f n) (𝒟.neck (cc n) x (ρ i)) (𝒟'.neck (cc' n) (x' i x h0) (1 / ((i : ℝ) + 1)))}
  let S : (TopologicalSpace.countableBasis X.S × TopologicalSpace.countableBasis X'.S) ⊕ ℕ → Set ι :=
    Sum.elim (fun z => if T z.1 z.2 ∈ l then T z.1 z.2 else univ) N
  have hfin := (finite_nodalPts X).to_subtype
  have hSl : ∀ j, S j ∈ l := by
    rintro (z | i)
    · change (if T z.1 z.2 ∈ l then T z.1 z.2 else univ) ∈ l
      split_ifs with h1
      exacts [h1, univ_mem]
    · exact eventually_all.2 fun x => by
        by_cases h0 : c.at' x = 0
        · exact (hS i x h0).mono fun n hn _ => hn
        · exact Eventually.of_forall fun n h => absurd h h0
  obtain ⟨e, he⟩ := exists_surjective_nat
    ((TopologicalSpace.countableBasis X.S × TopologicalSpace.countableBasis X'.S) ⊕ ℕ)
  refine ⟨S ∘ e, fun j => hSl _, fun l' hl' => ?_⟩
  have hall : ∀ j, S j ∈ l' := fun j => by obtain ⟨i, rfl⟩ := he j; exact hl' i
  constructor
  · intro p hp hn p' hp' hn' he V hV
    obtain ⟨V₀, hV₀, hpV, hVV⟩ := hb'.mem_nhds_iff.1 hV
    obtain ⟨W, hW, h1⟩ := h.core p hp hn p' hp' hn' he V₀ (hb'.mem_nhds hV₀ hpV)
    obtain ⟨W₀, hW₀, hpW, hWW⟩ := hb.mem_nhds_iff.1 hW
    have h2 : T W₀ V₀ ∈ l := h1.mono fun n hn y hy => hn y (hWW hy)
    have h3 : T W₀ V₀ ∈ l' := by
      have h4 := hall (Sum.inl (⟨W₀, hW₀⟩, ⟨V₀, hV₀⟩))
      change (if T W₀ V₀ ∈ l then T W₀ V₀ else univ) ∈ l' at h4
      rwa [if_pos h2] at h4
    refine ⟨W₀, hb.mem_nhds hW₀ hpW, Eventually.mono h3 fun n hn y hy => ?_⟩
    obtain ⟨y', hy', h5⟩ := hn y hy
    exact ⟨y', hVV hy', h5⟩
  · intro ρ' hρ'
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hρ'
    refine ⟨ρ i, hρ i, fun x h0 => ⟨x' i x h0, h0' i x h0, hx' i x h0, ?_⟩⟩
    exact Eventually.mono (hall (Sum.inr i)) fun n hn => (hn x h0).mono_right (neck_mono _ hi.le)

/-- A sequence of conditions which hold along an ultrafilter `𝒰 ≤ atTop` holds along a subsequence. -/
lemma exists_strictMono_of_ultrafilter {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {S : ℕ → Set ℕ} (hS : ∀ j, S j ∈ 𝒰) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j, ∀ᶠ n in atTop, s n ∈ S j := by
  have h1 : ∀ n, ∃ᶠ k in atTop, ∀ j ≤ n, k ∈ S j := fun n =>
    ((eventually_all_finite (finite_Iic n)).2 fun j _ => hS j).frequently.filter_mono h𝒰
  obtain ⟨s, hs, h2⟩ := extraction_forall_of_frequently h1
  exact ⟨s, hs, fun j => (eventually_ge_atTop j).mono fun n hn => h2 n j hn⟩

variable {Q : Type} [TopologicalSpace Q] [T2Space Q]

/-- **Memoir Lemma 3.4 for sequences**: a sequence of isomorphisms `φ_n : S_{c_n} → S'_{c'_n}` with
`U'_n ∘ φ_n = U_n` between convergent sequences of surfaces with maps has a subsequence which
converges to an isomorphism `φ₀ : S_c → S'_{c'}` with `u' ∘ φ₀ = u`. -/
theorem ConvergentFamily.exists_subseq (A : ConvergentFamily (atTop : Filter ℕ) 𝒟 Q)
    (A' : ConvergentFamily (atTop : Filter ℕ) 𝒟' Q) (φ : ∀ n, (A.surfs n).Iso (A'.surfs n))
    (hφ : ∀ᶠ n in atTop, ∀ t, A'.U n ((φ n).φ t) = A.U n t) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ φ₀ : A.surf.Iso A'.surf, (∀ ζ, A'.u (φ₀.φ ζ) = A.u ζ) ∧
      IsoConv atTop 𝒟 𝒟' (fun j => A.cc (s j)) (fun j => A'.cc (s j)) A.c A'.c
        (fun j => (φ (s j)).φ) φ₀.φ := by
  have h𝒰 : ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨φ₀, h1, h2⟩ := (A.pull id h𝒰).exists_limit (A'.pull id h𝒰) φ (h𝒰 hφ)
  obtain ⟨S, hS, h3⟩ := h2.exists_countable
  obtain ⟨s, hs, h4⟩ := exists_strictMono_of_ultrafilter h𝒰 hS
  exact ⟨s, hs, φ₀, h1, (h3 (map s atTop) h4).pull s tendsto_map⟩

end Subsequences

/-! ## 2. The derivatives -/

/-- **The convergence of the isomorphisms in holomorphic coordinates**: near a point `q` which is not
nodal, the maps `φ_n`, read in the coordinates of `Y_n` and `Y'_n`, are holomorphic functions on one
disc, and all their derivatives converge there locally uniformly to those of the limit. -/
theorem IsoData.tendsto_iteratedDeriv {𝒰 : Ultrafilter ι} {𝒟 : SmallDiskStructure X}
    {𝒟' : SmallDiskStructure X'} {Y Y' : ι → NodalSurface m} {Q : Type*} [TopologicalSpace Q]
    [T2Space Q] {Φ : Degeneration 𝒰 𝒟 Y} {Φ' : Degeneration 𝒰 𝒟' Y'} {U : ∀ n, (Y n).S → Q}
    {u : X.S → Q} {U' : ∀ n, (Y' n).S → Q} {u' : X'.S → Q} (I : IsoData Φ Φ' U u U' u') {q : X.S}
    (hq : q ∉ nodalPts X) : ∃ r > 0, r ≤ 1 ∧ ∀ j, TendstoLocallyUniformlyOn
      (fun n => iteratedDeriv j fun z => Φ'.coords (I.limMap q) n ((I.φ n).φ ((Φ.coords q n).symm z)))
      (iteratedDeriv j fun z => Φ'.coord (I.limMap q) (I.limMap ((Φ.coord q).symm z))) 𝒰 (ball 0 r) := by
  obtain ⟨r, hr, hr1, h, hh⟩ := I.exists_convTo hq
  obtain ⟨-, m2, m3, m4⟩ := Φ.coord_hol q hq
  have hs0 : (Φ.coord q).symm 0 = q := by rw [← m3, (Φ.coord q).left_inv m2]
  have hq' := I.limMap_notMem hq
  obtain ⟨k1, k2, k3, k4⟩ := Φ'.coord_hol _ hq'
  -- the limit in the coordinate
  have hlim : ∀ z ∈ ball (0 : ℂ) r, I.limMap ((Φ.coord q).symm z) = h z := fun z hz =>
    I.limMap_eq (Φ.lim_coords q hq z (ball_subset_ball hr1 hz) _ tendsto_const_nhds)
      ((hh z hz).2 _ tendsto_const_nhds)
  have h0 := hlim 0 (mem_ball_self hr)
  rw [hs0] at h0
  set e' := Φ'.coord (I.limMap q) with he'
  have hO : ∀ᶠ z in 𝓝 (0 : ℂ), h z ∈ e'.source ∧ e' (h z) ∈ ball (0 : ℂ) 1 := by
    have hc := (hh 0 (mem_ball_self hr)).1.1
    have h1 : e'.source ∩ e' ⁻¹' ball 0 1 ∈ 𝓝 (h 0) := by
      rw [← h0]
      exact (e'.isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨k2, by rw [mem_preimage, k3]; exact mem_ball_self one_pos⟩
    exact hc.eventually h1
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 hO
  set R := min r r₁
  have hR : 0 < R := lt_min hr hr₁
  -- continuous convergence in the coordinates
  have key : ∀ z ∈ ball (0 : ℂ) R, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) →
      (∀ᶠ n in 𝒰, I.read q n (ζ n) ∈ (Φ'.coords (I.limMap q) n).source) ∧
        Tendsto (fun n => Φ'.coords (I.limMap q) n (I.read q n (ζ n))) 𝒰 (𝓝 (e' (h z))) :=
    fun z hz ζ hζ => by
      have h2 := h1 z (ball_subset_ball (min_le_right _ _) hz)
      refine Φ'.coords_lim _ hq' _ h2.2 _ ?_
      rw [e'.left_inv h2.1]
      exact (hh z (ball_subset_ball (min_le_left _ _) hz)).2 ζ hζ
  have hs : ball (0 : ℂ) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hsrc : ∀ᶠ n in 𝒰, ∀ z ∈ closedBall (0 : ℂ) (R / 2),
      I.read q n z ∈ (Φ'.coords (I.limMap q) n).source := by
    refine eventually_forall_of_seq fun ζ hζ => ?_
    obtain ⟨z, hz, hz'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall _ _) hζ
    exact (key z (closedBall_subset_ball (by linarith) hz) ζ hz').1
  have hF : ∀ᶠ n in 𝒰, DifferentiableOn ℂ
      (fun z => Φ'.coords (I.limMap q) n (I.read q n z)) (ball 0 (R / 2)) := by
    filter_upwards [hsrc, Φ.coords_hol q hq, Φ'.coords_hol _ hq'] with n a b c z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball ((min_le_left _ _).trans hr1) (hs hz)
    exact ((HolInto.comp_iso (HolInto.of_chart b.1 analyticAt_id (b.2 hz1)) (I.φ n)).read c.1
      (a z (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt
  have hG : DifferentiableOn ℂ (fun z => e' (I.limMap ((Φ.coord q).symm z))) (ball 0 (R / 2)) := by
    have h2 : DifferentiableOn ℂ (fun z => e' (h z)) (ball 0 (R / 2)) := fun z hz =>
      ((hh z (ball_subset_ball (min_le_left _ _) (hs hz))).1.read k1
        (h1 z (ball_subset_ball (min_le_right _ _) (hs hz))).1).differentiableAt.differentiableWithinAt
    exact h2.congr fun z hz => by rw [hlim z (ball_subset_ball (min_le_left _ _) (hs hz))]
  have hconv : ContConv 𝒰 (fun n z => Φ'.coords (I.limMap q) n (I.read q n z))
      (fun z => e' (I.limMap ((Φ.coord q).symm z))) (ball 0 (R / 2)) := fun z hz ζ hζ => by
    beta_reduce
    rw [hlim z (ball_subset_ball (min_le_left _ _) (hs hz))]
    exact (key z (hs hz) ζ hζ).2
  refine ⟨R / 2, by positivity, by linarith [min_le_left r r₁], fun j => ?_⟩
  suffices h2 : (∀ᶠ n in 𝒰, DifferentiableOn ℂ (iteratedDeriv j
      (fun z => Φ'.coords (I.limMap q) n (I.read q n z))) (ball 0 (R / 2))) ∧
      TendstoLocallyUniformlyOn (fun n => iteratedDeriv j
        (fun z => Φ'.coords (I.limMap q) n (I.read q n z)))
        (iteratedDeriv j fun z => e' (I.limMap ((Φ.coord q).symm z))) 𝒰 (ball 0 (R / 2)) from h2.2
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ⟨hF, hconv.tendstoLocallyUniformlyOn isOpen_ball hG.continuousOn⟩
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    exact ⟨ih.1.mono fun n hn => hn.deriv isOpen_ball, ih.2.deriv ih.1 isOpen_ball⟩

/-! ## 3. Rigidity -/

/-- **Isomorphisms in a finite set which converge pointwise are eventually constant.** -/
theorem eventually_eq_of_tendsto {l : Filter ι} {G : Set (X.Iso X')} (hG : G.Finite) {g : ι → X.Iso X'}
    (hg : ∀ᶠ n in l, g n ∈ G) {g₀ : X.Iso X'}
    (h : ∀ p ∉ nodalPts X, Tendsto (fun n => (g n).φ p) l (𝓝 (g₀.φ p))) : ∀ᶠ n in l, g n = g₀ := by
  have h1 : ∀ᶠ n in l, ∀ f ∈ G, f ≠ g₀ → g n ≠ f := (eventually_all_finite hG).2 fun f _ => by
    by_cases hf : f = g₀
    · exact Eventually.of_forall fun _ h => absurd hf h
    · obtain ⟨p, hp, hne⟩ : ∃ p ∉ nodalPts X, f.φ p ≠ g₀.φ p := by
        by_contra hcon
        push Not at hcon
        exact hf (iso_eq_of_eq_off_nodal hcon)
      filter_upwards [(h p hp).eventually_ne hne.symm] with n hn _ he
      exact hn (by rw [he])
  filter_upwards [hg, h1] with n h2 h3
  by_contra hne
  exact h3 _ h2 hne rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q}

private lemma stableMapIso_eq {k : ℕ} {δ₀ : ℝ} {α α' : StableMap om m k δ₀} {f g : StableMap.Iso α α'}
    (h : f.φ = g.φ) : f = g := by
  obtain ⟨F, hF⟩ := f
  obtain ⟨G, hG⟩ := g
  obtain rfl : F = G := h
  rfl

/-- **Isomorphisms of stable maps which converge pointwise are eventually constant.** -/
theorem eventually_eq_of_tendsto_stableMap {k : ℕ} (hk : 3 ≤ k) {δ₀ : ℝ} {α α' : StableMap om m k δ₀}
    {l : Filter ι} {g : ι → StableMap.Iso α α'} {g₀ : StableMap.Iso α α'}
    (h : ∀ p ∉ nodalPts α.dom, Tendsto (fun n => (g n).φ.φ p) l (𝓝 (g₀.φ.φ p))) :
    ∀ᶠ n in l, g n = g₀ := by
  have hfin := finite_stableMap_automorphisms hk α
  have hinj : Injective fun f : StableMap.Iso α α' => f.trans g₀.symm := fun f f' hf => by
    have h1 : ∀ p, f.φ.φ p = f'.φ.φ p := fun p => by
      have h2 := congrArg (fun F : StableMap.Iso α α => F.φ.φ p) hf
      exact g₀.φ.φ.symm.injective h2
    exact stableMapIso_eq (NodalSurface.Iso.ext h1)
  have := Finite.of_injective _ hinj
  have h1 := eventually_eq_of_tendsto (finite_range fun f : StableMap.Iso α α' => f.φ)
    (Eventually.of_forall fun n => mem_range_self (g n)) h
  filter_upwards [h1] with n hn using stableMapIso_eq hn

namespace GoodData

variable {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α}
  {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {α' : StableMap om m 3 (δ 0)} {D' : GoodData α'} {o' : NodeOrder α'.dom}
  {β' : ℝ → ℝ} {hβ' : IsCutoff β'}
  (hT : SmallDiskStructure.TorusConstituents α.dom) (hT' : SmallDiskStructure.TorusConstituents α'.dom)

/-- **Lemma 3.4 for sequences in good families.** -/
theorem exists_subseq_iso {qq : ℕ → D.params o hβ} {q : D.params o hβ}
    (hq : Tendsto qq atTop (𝓝 q)) {qq' : ℕ → D'.params o' hβ'} {q' : D'.params o' hβ'}
    (hq' : Tendsto qq' atTop (𝓝 q')) (Φ : ∀ n, StableMap.Iso (fam hT (qq n)) (fam hT' (qq' n))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ Φ₀ : StableMap.Iso (fam hT q) (fam hT' q'),
      IsoConv atTop D.𝒟 D'.𝒟 (fun j => (gl (qq (s j))).toPlumbing)
        (fun j => (gl (qq' (s j))).toPlumbing) (gl q).toPlumbing (gl q').toPlumbing
        (fun j => (Φ (s j)).φ.φ) Φ₀.φ.φ := by
  obtain ⟨s, hs, φ₀, h1, h2⟩ := (convergentFamily hT hq).exists_subseq (convergentFamily hT' hq')
    (fun n => (Φ n).φ) (Eventually.of_forall fun n => (Φ n).comm)
  exact ⟨s, hs, ⟨φ₀, h1⟩, h2⟩

/-- **Rigidity of the canonical isomorphisms**: if `(g_n)_{a_n} : α_{q_n} → α_{g_n ∗ q_n}`, `q_n → 0`,
converge to the automorphism `g₀` of `α` at the points which are not nodal, then `g_n = g₀`
eventually. -/
theorem eventually_eq_of_famIso {𝒰 : Ultrafilter ι} {qq : ι → D.params o hβ}
    (hq : Tendsto qq 𝒰 (𝓝 (zeroPar D o hβ))) {g : ι → StableMap.Iso α α} {g₀ : StableMap.Iso α α}
    (h : ∀ p ∉ nodalPts α.dom, GluedLim D.𝒟 𝒰 (gl (zeroPar D o hβ)).toPlumbing
      (fun n => (gl (g n • qq n)).toPlumbing)
      (fun n => (famIso hT (g n) rfl).φ.φ (pr hT (qq n) p))
      (D.𝒟.proj (gl (zeroPar D o hβ)).toPlumbing (g₀.φ.φ p))) : ∀ᶠ n in 𝒰, g n = g₀ := by
  have hfin := finite_stableMap_automorphisms le_rfl α
  obtain ⟨g₁, h1⟩ : ∃ g₁, ∀ᶠ n in 𝒰, g n = g₁ :=
    Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun n => ⟨g n, rfl⟩)
  have h2 : Tendsto (fun n => g n • qq n) 𝒰 (𝓝 (zeroPar D o hβ)) := by
    have h3 : Continuous fun q : D.params o hβ => g₁ • q :=
      ((D.continuous_act g₁).comp continuous_subtype_val).subtype_mk _
    have h5 := (h3.tendsto (zeroPar D o hβ)).comp hq
    rw [smul_zeroPar] at h5
    exact h5.congr' (h1.mono fun n hn => by simp only [comp, hn])
  have hc : Tendsto (fun n => (gl (g n • qq n)).toPlumbing) 𝒰 (𝓝 (gl (zeroPar D o hβ)).toPlumbing) :=
    tendsto_gl h2
  suffices h3 : g₁ = g₀ by rw [← h3]; exact h1
  have h4 : ∀ p ∉ nodalPts α.dom, g₁.φ.φ p = g₀.φ.φ p := fun p hp => by
    have h5 : GluedLim D.𝒟 𝒰 (gl (zeroPar D o hβ)).toPlumbing (fun n => (gl (g n • qq n)).toPlumbing)
        (fun n => (famIso hT (g n) rfl).φ.φ (pr hT (qq n) p))
        (D.𝒟.proj (gl (zeroPar D o hβ)).toPlumbing (g₁.φ.φ p)) := by
      refine ⟨_, mem_dom_zero _, fun h => hp ((mem_nodalPts_iso g₁.φ).1 h), rfl, fun _ => g₁.φ.φ p,
        tendsto_const_nhds, ?_⟩
      filter_upwards [h1, mem_dom_of_tendsto (tendsto_gl hq) tendsto_const_nhds (mem_dom_zero p) hp]
        with n a b
      rw [famIso_proj hT (g n) rfl b, a]; rfl
    exact ((proj_eq_iff (mem_dom_zero _) (mem_dom_zero _)).1 (gluedLim_unique hc h5 (h p hp))
      ).resolve_right fun ⟨y, h⟩ => h.1 (gl_zero_at y)
  exact stableMapIso_eq (iso_eq_of_eq_off_nodal h4)

end GoodData

end GWMemoir.General
