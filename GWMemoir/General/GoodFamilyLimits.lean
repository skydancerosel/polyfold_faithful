import GWMemoir.General.GoodFamilyIsomorphisms
import GWMemoir.General.GluedConvergence

/-!
# Isomorphisms between the stable maps of good families: Propositions 3.3 and 3.5

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Propositions 3.3 and 3.5
with Lemma 3.4, and the proof of Theorem 3.22.

Let `q ↦ α_q` be the family of stable maps defined by good data `D` centred at `α`.

* `GoodData.convergentFamily`: `α_{q_n} → α_q` for `q_n → q`, in the sense of `ConvergentFamily`.
* **`GoodData.exists_limit_iso`**, `GoodData.exists_limit_iso_dom`: isomorphisms `Φ_n : α_{q_n} → α'_{q'_n}` with `q_n → q`, `q'_n → q'`
  converge, along an ultrafilter, to an isomorphism `α_q → α'_{q'}`, in the sense of `IsoConv`.
* **`GoodData.exists_aut_near_zero`** (Proposition 3.5): for `q, q'` near `0` every isomorphism
  `Φ : α_q → α_{q'}` is close to an automorphism `g` of `α`: discs about the points `z ∈ Σ` are mapped
  into given discs about `g(z)`, and thin necks into given necks.
* **`GoodData.exists_aut_near_zero_of_compact`** (Proposition 3.3): given a compact set `K` and an open
  set `V` of points of `S` which are not nodal, such that `g(K) ⊆ V` for every automorphism `g` of `α`
  — more generally, families `K_i` and `V_{g,i}` with `g(K_i) ⊆ V_{g,i}` — every isomorphism
  `Φ : α_q → α_{q'}` with `q, q'` near `0` satisfies `Φ(K_i) ⊆ V_{g,i}` for some `g`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q}

namespace GoodData

open NodalSurface SmallDiskStructure

variable {ι : Type} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α}
  {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {δ' : ℕ → ℝ} {α' : StableMap om m 3 (δ' 0)} {D' : GoodData α'} {o' : NodeOrder α'.dom}
  {β' : ℝ → ℝ} {hβ' : IsCutoff β'}

section Limit

variable [T2Space Q] (hT : SmallDiskStructure.TorusConstituents α.dom)
  (hT' : SmallDiskStructure.TorusConstituents α'.dom)

/-! ## 1. The convergence of the stable maps -/

/-- `exp_u(η_n) → exp_u(η)` locally uniformly. -/
theorem tendsto_expMap_prod {l : Filter ι} {q : D.params o hβ} {qq : ι → D.params o hβ}
    (hq : Tendsto qq l (𝓝 q)) (p : α.dom.S) :
    Tendsto (fun z : ι × α.dom.S => expMap D.L α.u (D.secOf (qq z.1).1) z.2) (l ×ˢ 𝓝 p)
      (𝓝 (expMap D.L α.u (D.secOf q.1) p)) :=
  tendsto_iff_ultrafilter _ _ _ |>.2 fun _ h𝒱 =>
    tendsto_expMap_secOf (hq.comp (tendsto_fst.mono_left h𝒱)) (tendsto_snd.mono_left h𝒱)

/-- **`α_{q_n} → α_q`** for `q_n → q`, along an arbitrary filter. -/
def convergentFamily {l : Filter ι} {q : D.params o hβ} {qq : ι → D.params o hβ}
    (hq : Tendsto qq l (𝓝 q)) : ConvergentFamily l D.𝒟 Q where
  c := (gl q).toPlumbing
  cc n := (gl (qq n)).toPlumbing
  tendsto_c := tendsto_iff_ultrafilter _ _ _ |>.2 fun _ h𝒱 => tendsto_gl (hq.mono_left h𝒱)
  k := str q
  kk n := str (qq n)
  agrees := agreesOn_str q
  agrees' n := agreesOn_str (qq n)
  tendsto_k := by
    have h1 : Tendsto (fun n => (qq n).1.2.1) l (𝓝 q.1.2.1) :=
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).tendsto q).comp hq
    exact (D.family.𝔡.smooth _ (D.family.v_mem (base q))).continuousAt.tendsto.comp h1
  u := (fam hT q).u
  U n := (fam hT (qq n)).u
  cont := (fam hT q).continuous
  core _ hp hn := core_gluedMap
    (tendsto_iff_ultrafilter _ _ _ |>.2 fun _ h𝒱 => tendsto_gl (hq.mono_left h𝒱))
    (tendsto_expMap_prod hq) hβ (fun n => glueCharts_expMap (small_secOf (qq n)))
    (glueCharts_expMap (small_secOf q)) (longNecks_toPlumbing _) hp hn
  neck _ h0 _ hV := neck_gluedMap
    (tendsto_iff_ultrafilter _ _ _ |>.2 fun _ h𝒱 => tendsto_gl (hq.mono_left h𝒱))
    (tendsto_expMap_prod hq) hβ (fun n => glueCharts_expMap (small_secOf (qq n)))
    (glueCharts_expMap (small_secOf q))
    (fun x => (glueAdmissible q).map_matching _ _ (by rw [Sym2.eq_swap]; exact pair_mem x)) h0 hV
  stable := stableWith_stableMap (fam hT q)

/-- **Lemma 3.4 for good families**: isomorphisms `Φ_n : α_{q_n} → α'_{q'_n}` with `q_n → q` and
`q'_n → q'` converge along an ultrafilter to an isomorphism `α_q → α'_{q'}`.  Here `D` and `D'` may
belong to different sequences of exponents `δ`, `δ'`. -/
theorem exists_limit_iso_dom (𝒰 : Ultrafilter ι) {qq : ι → D.params o hβ} {q : D.params o hβ}
    (hq : Tendsto qq 𝒰 (𝓝 q)) {qq' : ι → D'.params o' hβ'} {q' : D'.params o' hβ'}
    (hq' : Tendsto qq' 𝒰 (𝓝 q')) (Φ : ∀ n, (fam hT (qq n)).dom.Iso (fam hT' (qq' n)).dom)
    (hΦ : ∀ n t, (fam hT' (qq' n)).u ((Φ n).φ t) = (fam hT (qq n)).u t) :
    ∃ Φ₀ : (fam hT q).dom.Iso (fam hT' q').dom, (∀ t, (fam hT' q').u (Φ₀.φ t) = (fam hT q).u t) ∧
      IsoConv 𝒰 D.𝒟 D'.𝒟 (fun n => (gl (qq n)).toPlumbing) (fun n => (gl (qq' n)).toPlumbing)
        (gl q).toPlumbing (gl q').toPlumbing (fun n => (Φ n).φ) Φ₀.φ :=
  (convergentFamily hT hq).exists_limit (convergentFamily hT' hq') Φ (Eventually.of_forall hΦ)

/-- **Lemma 3.4 for good families**, for isomorphisms of stable maps. -/
theorem exists_limit_iso {α' : StableMap om m 3 (δ 0)} {D' : GoodData α'} {o' : NodeOrder α'.dom}
    (hT' : SmallDiskStructure.TorusConstituents α'.dom)
    (𝒰 : Ultrafilter ι) {qq : ι → D.params o hβ} {q : D.params o hβ}
    (hq : Tendsto qq 𝒰 (𝓝 q)) {qq' : ι → D'.params o' hβ'} {q' : D'.params o' hβ'}
    (hq' : Tendsto qq' 𝒰 (𝓝 q')) (Φ : ∀ n, StableMap.Iso (fam hT (qq n)) (fam hT' (qq' n))) :
    ∃ Φ₀ : StableMap.Iso (fam hT q) (fam hT' q'), IsoConv 𝒰 D.𝒟 D'.𝒟
      (fun n => (gl (qq n)).toPlumbing) (fun n => (gl (qq' n)).toPlumbing) (gl q).toPlumbing
      (gl q').toPlumbing (fun n => (Φ n).φ.φ) Φ₀.φ.φ := by
  obtain ⟨φ₀, h1, h2⟩ := exists_limit_iso_dom hT hT' 𝒰 hq hq' (fun n => (Φ n).φ) fun n => (Φ n).comm
  exact ⟨⟨φ₀, h1⟩, h2⟩

/-! ## 2. Isomorphisms near the centre -/

lemma gl_zero_at (x : nodalPts α.dom) : (gl (zeroPar D o hβ)).toPlumbing.at' x = 0 :=
  ((gl (zeroPar D o hβ)).toPlumbing_at_eq_zero).2 rfl

lemma mem_dom_zero (p : α.dom.S) : p ∈ D.𝒟.dom (gl (zeroPar D o hβ)).toPlumbing :=
  fun x hx => absurd (gl_zero_at x) hx

/-- **At the centre** the limit is given by an automorphism `g` of `α`. -/
theorem exists_limit_aut_conv (𝒰 : Ultrafilter ι) {qq qq' : ι → D.params o hβ}
    (hq : Tendsto qq 𝒰 (𝓝 (zeroPar D o hβ))) (hq' : Tendsto qq' 𝒰 (𝓝 (zeroPar D o hβ)))
    (Φ : ∀ n, StableMap.Iso (fam hT (qq n)) (fam hT (qq' n))) :
    ∃ g : StableMap.Iso α α,
      (∀ p ∉ nodalPts α.dom, ∀ V ∈ 𝓝 (g.φ.φ p), ∃ W ∈ 𝓝 p, ∀ᶠ n in 𝒰, ∀ y ∈ W, ∃ y' ∈ V,
        (Φ n).φ.φ (pr hT (qq n) y) = pr hT (qq' n) y') ∧
      ∀ ρ' > 0, ∃ ρ > 0, ∀ x, ∀ᶠ n in 𝒰, MapsTo (Φ n).φ.φ (D.𝒟.neck (gl (qq n)).toPlumbing x ρ)
        (D.𝒟.neck (gl (qq' n)).toPlumbing (nodalMap g.φ x) ρ') := by
  obtain ⟨Φ₀, h1, h2⟩ := exists_limit_iso hT hT 𝒰 hq hq' Φ
  let g : StableMap.Iso α α := ((isoZero hT).trans Φ₀).trans (isoZero hT).symm
  have hg : ∀ p, D.𝒟.proj (gl (zeroPar D o hβ)).toPlumbing (g.φ.φ p) =
      Φ₀.φ.φ (D.𝒟.proj (gl (zeroPar D o hβ)).toPlumbing p) := fun p =>
    (isoZero hT).φ.φ.apply_symm_apply _
  refine ⟨g, fun p hp V hV => ?_, fun ρ' hρ' => ?_⟩
  · exact h1 p (mem_dom_zero p) hp (g.φ.φ p) (mem_dom_zero _)
      (fun h => hp ((mem_nodalPts_iso g.φ).1 h)) (hg p) V hV
  · obtain ⟨ρ, hρ, h3⟩ := h2 ρ' hρ'
    refine ⟨ρ, hρ, fun x => ?_⟩
    obtain ⟨x', h4, h5, h6⟩ := h3 x (gl_zero_at x)
    have h7 : x' = nodalMap g.φ x := Subtype.ext (by
      rw [← hg] at h5
      exact ((proj_eq_iff (mem_dom_zero _) (mem_dom_zero _)).1 h5).resolve_right
        (fun ⟨y, h⟩ => h.1 (gl_zero_at y)) |>.symm)
    rw [← h7]; exact h6

/-- The argument by contradiction: a property of `(q, q', j)` which holds eventually along every
ultrafilter converging to `(0, 0, ∞)`, for every choice of isomorphisms, holds for one `j` and all
`(q, q')` near `0`. -/
lemma exists_nat_near_zero {P : (D.params o hβ × D.params o hβ) → ℕ → Prop}
    (h : ∀ (ι : Type) (𝒰 : Ultrafilter ι) (s : ι → D.params o hβ × D.params o hβ) (j : ι → ℕ),
      Tendsto s 𝒰 (𝓝 (zeroPar D o hβ, zeroPar D o hβ)) → Tendsto j 𝒰 atTop →
      (∀ i, ¬ P (s i) (j i)) → False) :
    ∃ j, ∀ᶠ p : D.params o hβ × D.params o hβ in 𝓝 (zeroPar D o hβ, zeroPar D o hβ), P p j := by
  have key : ∀ᶠ z in 𝓝 (zeroPar D o hβ, zeroPar D o hβ) ×ˢ (atTop : Filter ℕ), P z.1 z.2 := by
    by_contra hcon
    set B := {z : (D.params o hβ × D.params o hβ) × ℕ | ¬ P z.1 z.2}
    have h1 : NeBot (comap (Subtype.val : B → _)
        (𝓝 (zeroPar D o hβ, zeroPar D o hβ) ×ˢ (atTop : Filter ℕ))) :=
      comap_neBot_iff_frequently.2 ((not_eventually.1 hcon).mono fun z hz => ⟨⟨z, hz⟩, rfl⟩)
    have h2 : Tendsto (Subtype.val : B → _) (Ultrafilter.of (comap (Subtype.val : B → _)
        (𝓝 (zeroPar D o hβ, zeroPar D o hβ) ×ˢ (atTop : Filter ℕ))) : Filter B)
        (𝓝 (zeroPar D o hβ, zeroPar D o hβ) ×ˢ (atTop : Filter ℕ)) :=
      tendsto_comap.mono_left (Ultrafilter.of_le _)
    exact h B _ (fun z => z.1.1) (fun z => z.1.2) (tendsto_fst.comp h2) (tendsto_snd.comp h2)
      fun z => z.2
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 key
  obtain ⟨j, hj⟩ := Filter.nonempty_of_mem hB
  exact ⟨j, by filter_upwards [hA] with p hp using hAB (mk_mem_prod hp hj)⟩

/-- **Memoir Propositions 3.3 and 3.5 at the centre.** -/
theorem exists_aut_near_zero {V : α.dom.S → Set α.dom.S} (hV : ∀ z ∈ D.stabSet, V z ∈ 𝓝 z) {ρ' : ℝ}
    (hρ' : 0 < ρ') :
    ∃ W : α.dom.S → Set α.dom.S, (∀ z ∈ D.stabSet, W z ∈ 𝓝 z) ∧ ∃ ρ > 0,
    ∀ᶠ p : D.params o hβ × D.params o hβ in 𝓝 (zeroPar D o hβ, zeroPar D o hβ), ∀ Φ : StableMap.Iso (fam hT p.1) (fam hT p.2),
      ∃ g : StableMap.Iso α α,
      (∀ z ∈ D.stabSet, ∀ y ∈ W z, ∃ y' ∈ V (g.φ.φ z), Φ.φ.φ (pr hT p.1 y) = pr hT p.2 y') ∧
      ∀ x, MapsTo Φ.φ.φ (D.𝒟.neck (gl p.1).toPlumbing x ρ)
        (D.𝒟.neck (gl p.2).toPlumbing (nodalMap g.φ x) ρ') := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E2 α.dom.S
  choose b hb using fun z : α.dom.S => (𝓝 z).exists_antitone_basis
  refine (exists_nat_near_zero (D := D) (o := o) (hβ := hβ)
    (P := fun (p : D.params o hβ × D.params o hβ) j => ∀ Φ : StableMap.Iso (fam hT p.1) (fam hT p.2), ∃ g : StableMap.Iso α α,
      (∀ z ∈ D.stabSet, ∀ y ∈ b z j, ∃ y' ∈ V (g.φ.φ z), Φ.φ.φ (pr hT p.1 y) = pr hT p.2 y') ∧
      ∀ x, MapsTo Φ.φ.φ (D.𝒟.neck (gl p.1).toPlumbing x (1 / ((j : ℝ) + 1)))
        (D.𝒟.neck (gl p.2).toPlumbing (nodalMap g.φ x) ρ')) ?_).elim fun j hj =>
          ⟨fun z => b z j, fun z _ => (hb z).1.mem_of_mem trivial, 1 / ((j : ℝ) + 1), by positivity, hj⟩
  intro ι 𝒰 s j hs hj hbad
  simp only [not_forall] at hbad
  choose Φ hΦ using hbad
  obtain ⟨g, h1, h2⟩ := exists_limit_aut_conv hT 𝒰 ((continuous_fst.tendsto _).comp hs)
    ((continuous_snd.tendsto _).comp hs) Φ
  have := (finite_nodalPts α.dom).to_subtype
  have h3 : ∀ᶠ i in 𝒰, ∀ z ∈ D.stabSet, ∀ y ∈ b z (j i), ∃ y' ∈ V (g.φ.φ z),
      (Φ i).φ.φ (pr hT (s i).1 y) = pr hT (s i).2 y' :=
    (eventually_all_finite D.stab.finite).2 fun z hz => by
      obtain ⟨W, hW, h4⟩ := h1 z (D.stab.notMem_nodalPts hz) (V (g.φ.φ z))
        (hV _ (D.stab.apply_mem g hz))
      obtain ⟨k, -, hk⟩ := (hb z).1.mem_iff.1 hW
      filter_upwards [h4, hj.eventually_ge_atTop k] with i c1 c2 y hy
      exact c1 y (hk ((hb z).2 c2 hy))
  obtain ⟨ρ, hρ, h5⟩ := h2 ρ' hρ'
  have h6 : ∀ᶠ i in 𝒰, 1 / ((j i : ℝ) + 1) < ρ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hj).eventually_lt_const hρ
  obtain ⟨i, c1, c2, c3⟩ := (h3.and ((eventually_all.2 h5).and h6)).exists
  exact hΦ i ⟨g, c1, fun x => (c2 x).mono_left (neck_mono x c3.le)⟩

/-- **Memoir Proposition 3.3 at the centre**, for compact sets: let `K_i` be finitely many compact sets of
points of `S` which are not nodal, and let `V_{g,i}` be neighbourhoods of `g(K_i)`, for the
automorphisms `g` of `α`.  Every isomorphism `Φ : α_q → α_{q'}` with `q, q'` near `0` maps the
classes of the points of `K_i` to classes of points of `V_{g,i}`, for some `g`. -/
theorem exists_aut_near_zero_of_compact {I : Type} [Finite I] {K : I → Set α.dom.S}
    (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, ∀ p ∈ K i, p ∉ nodalPts α.dom)
    {V : StableMap.Iso α α → I → Set α.dom.S} (hV : ∀ g i, ∀ p ∈ K i, V g i ∈ 𝓝 (g.φ.φ p)) :
    ∀ᶠ p : D.params o hβ × D.params o hβ in 𝓝 (zeroPar D o hβ, zeroPar D o hβ), ∀ Φ : StableMap.Iso (fam hT p.1) (fam hT p.2),
      ∃ g : StableMap.Iso α α, ∀ i, ∀ y ∈ K i, ∃ y' ∈ V g i,
        Φ.φ.φ (pr hT p.1 y) = pr hT p.2 y' := by
  refine (exists_nat_near_zero (D := D) (o := o) (hβ := hβ)
    (P := fun (p : D.params o hβ × D.params o hβ) _ => ∀ Φ : StableMap.Iso (fam hT p.1) (fam hT p.2), ∃ g : StableMap.Iso α α,
      ∀ i, ∀ y ∈ K i, ∃ y' ∈ V g i, Φ.φ.φ (pr hT p.1 y) = pr hT p.2 y') ?_).elim fun _ hj => hj
  intro ι 𝒰 s j hs hj hbad
  simp only [not_forall] at hbad
  choose Φ hΦ using hbad
  obtain ⟨g, h1, -⟩ := exists_limit_aut_conv hT 𝒰 ((continuous_fst.tendsto _).comp hs)
    ((continuous_snd.tendsto _).comp hs) Φ
  have h3 : ∀ i, ∀ᶠ n in 𝒰, ∀ y ∈ K i, ∃ y' ∈ V g i,
      (Φ n).φ.φ (pr hT (s n).1 y) = pr hT (s n).2 y' := fun i => by
    choose! W hW h4 using fun p (hp : p ∈ K i) => h1 p (hKn i p hp) (V g i) (hV g i p hp)
    obtain ⟨t, ht, htK⟩ := (hK i).elim_nhds_subcover W hW
    filter_upwards [(eventually_all_finset t).2 fun p hp => h4 p (ht p hp)] with n hn y hy
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (htK hy)
    exact hn p hp y hyp
  obtain ⟨n, hn⟩ := (eventually_all.2 h3).exists
  exact hΦ n ⟨g, hn⟩

end Limit

end GoodData

end GWMemoir.General
