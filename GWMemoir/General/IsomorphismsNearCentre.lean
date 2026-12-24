import GWMemoir.General.GluedConvergence
import GWMemoir.General.GoodDiscsExist
import GWMemoir.General.GoodFamilyIsomorphisms

/-!
# Isomorphisms between glued stable maps near `(S, j, M, D, u)`: Propositions 3.3 and 3.5

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Propositions 3.3 and 3.5
and Lemma 3.4 (with Appendix 5.2).

Let `𝒟` be a small disc structure of `(S, j, M, D)` and `u : S → Q` a continuous map with equal values at
the nodal pairs which satisfies the stability condition by components.  A point of the parameter
space `NearPar X Q` is a triple `(c, k, u')` of a gluing parameter, an almost complex structure
(`C^∞`-topology) and a continuous map (`C⁰`-topology); it stands for `(S_c, k, M_c, D_c, ⊕_c u')`.
The memoir takes `k = j(a, v)`; here `k` is any structure which agrees with `j` on the discs.

* `StableWith.of_iso`: the stability condition by components is invariant under isomorphisms.
* `NearIso 𝒟 β ψ p p'`: isomorphisms `φ : (S_c, k, ⊕_c u') → (S_{c'}, k', ⊕_{c'} u'')`.
* **`exists_limit_aut_of_near`** (Lemma 3.4): along an ultrafilter, isomorphisms between surfaces with
  maps which converge to `(S, j, M, D, u)` converge to an automorphism of `(S, j, M, D, u)`.
* **`exists_aut_near_compact`** (Proposition 3.3) and **`exists_aut_near`** (Proposition 3.5).
* **`GoodDiscs.proposition_3_3`**, **`GoodDiscs.proposition_3_5`**: the same for the discs
  `D_z = {|κ_z| ≤ r}` about the points `z` of a stabilization `Σ`.  The memoir's `D_z(-h)` and `Z_a(-h)`
  are `{|κ_z| ≤ r e^{-2πh}}` and the necks `{|z_x|, |z_y| ≤ e^{-2πh}}`.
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

/-! ## 1. The stability condition under isomorphisms -/

section Transport

variable {m : ℕ} {X Y : NodalSurface m}

private lemma image_component (e : X.Iso Y) (x : X.S) :
    e.φ '' connectedComponent x = connectedComponent (e.φ x) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · exact (isPreconnected_connectedComponent.image _ e.φ.continuous.continuousOn).subset_connectedComponent
      (mem_image_of_mem _ mem_connectedComponent)
  · have h := (isPreconnected_connectedComponent (x := e.φ x)).image _
      e.φ.symm.continuous.continuousOn
    have h1 := h.subset_connectedComponent (x := x)
      ⟨e.φ x, mem_connectedComponent, e.φ.symm_apply_apply x⟩
    exact ⟨e.φ.symm y, h1 (mem_image_of_mem _ hy), e.φ.apply_symm_apply y⟩

private lemma image_special_iso (e : X.Iso Y) : e.φ '' X.special = Y.special := by
  have h1 : e.φ '' range X.marked = range Y.marked := by
    rw [← range_comp]; exact congrArg range (funext e.marked)
  have h2 : e.φ '' nodalPts X = nodalPts Y := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (mem_nodalPts_iso e).2 hx
    · intro hy
      refine ⟨e.φ.symm y, (mem_nodalPts_iso e).1 ?_, e.φ.apply_symm_apply y⟩
      rwa [show e.φ (e.φ.symm y) = y from e.φ.apply_symm_apply y]
  change e.φ '' (range X.marked ∪ nodalPts X) = range Y.marked ∪ nodalPts Y
  rw [image_union, h1, h2]

private lemma comm_pi1 {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B)
    (hA : ∀ (x : A) (a b : FundamentalGroup A x), a * b = b * a) (y : B)
    (a b : FundamentalGroup B y) : a * b = b * a := by
  obtain ⟨x, rfl⟩ := h.surjective y
  have key : ∀ a : FundamentalGroup B (h x), ∃ a', FundamentalGroup.map (h : C(A, B)) x a' = a := by
    intro a
    induction a using Quotient.inductionOn with
    | h p =>
      let q : Path x x := ⟨⟨fun t => h.symm (p t), h.symm.continuous.comp p.continuous⟩, by simp, by simp⟩
      refine ⟨FundamentalGroup.fromPath ⟦q⟧, congrArg (Quotient.mk _) ?_⟩
      ext t
      exact h.apply_symm_apply (p t)
  obtain ⟨a', rfl⟩ := key a
  obtain ⟨b', rfl⟩ := key b
  rw [← map_mul, ← map_mul, hA]

private lemma unstable_iso (e : X.Iso Y) {x : X.S} (h : X.IsUnstableComponent x) :
    Y.IsUnstableComponent (e.φ x) := by
  have hi : Injective e.φ := e.φ.injective
  have h1 := image_component e x
  have h2 : e.φ '' (X.special ∩ connectedComponent x) = Y.special ∩ connectedComponent (e.φ x) := by
    rw [image_inter hi, h1, image_special_iso]
  let H : connectedComponent x ≃ₜ connectedComponent (e.φ x) :=
    (e.φ.toHomeomorph.image (connectedComponent x)).trans (Homeomorph.setCongr h1)
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · refine Or.inl ⟨H.symm.toHomotopyEquiv.simplyConnectedSpace, ?_⟩
    rw [← h2, ncard_image_of_injective _ hi]; exact b
  · exact Or.inr ⟨comm_pi1 H a, by rw [← h2, b, image_empty]⟩

/-- **The stability condition by components is invariant under isomorphisms.** -/
theorem StableWith.of_iso {Q : Type*} (e : X.Iso Y) {u : X.S → Q} {v : Y.S → Q}
    (h : StableWith X u) (hv : ∀ p, v (e.φ p) = u p) : StableWith Y v := by
  intro y hy
  have h1 : X.IsUnstableComponent (e.symm.φ y) := unstable_iso e.symm hy
  obtain ⟨z, hz, hne⟩ := h _ h1
  have h2 : e.φ (e.symm.φ y) = y := e.φ.apply_symm_apply y
  refine ⟨e.φ z, ?_, ?_⟩
  · rw [← h2, ← image_component]; exact mem_image_of_mem _ hz
  · rw [hv, ← h2, hv]; exact hne

end Transport

/-! ## 2. The surfaces with maps near `(S, j, M, D, u)` -/

/-- The parameters `(c, k, u')`. -/
abbrev NearPar {m : ℕ} (X : NodalSurface m) (Q : Type) [TopologicalSpace Q] : Type :=
  PlumbingPar X × AlmostComplexStructure E2 X.S × C(X.S, Q)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {ι : Type} {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X}
  {β : ℝ → ℝ} {ψ : nodalPts X → OpenPartialHomeomorph Q E}

variable (𝒟 β ψ) in
/-- **Isomorphisms** `φ : (S_c, k, M_c, D_c, ⊕_c u') → (S_{c'}, k', M_{c'}, D_{c'}, ⊕_{c'} u'')`. -/
structure NearIso (p p' : NearPar X Q) where
  agrees : 𝒟.AgreesOn p.2.1
  agrees' : 𝒟.AgreesOn p'.2.1
  φ : (𝒟.glueC p.1 p.2.1 agrees).Iso (𝒟.glueC p'.1 p'.2.1 agrees')
  comm : ∀ t, 𝒟.gluedMap p'.1 β ψ p'.2.2 (φ.φ t) = 𝒟.gluedMap p.1 β ψ p.2.2 t

variable {u : C(X.S, Q)}

/-- Maps which are `C⁰`-close to `u` map the discs into the domains of the charts `ψ_x`. -/
lemma eventually_glueCharts (hψ : 𝒟.GlueCharts ψ u) : ∀ᶠ v : C(X.S, Q) in 𝓝 u, 𝒟.GlueCharts ψ v := by
  have := (finite_nodalPts X).to_subtype
  have h : ∀ᶠ v : C(X.S, Q) in 𝓝 u, ∀ x, MapsTo v (𝒟.cdisk x 1) (ψ x).source :=
    eventually_all.2 fun x => ContinuousMap.eventually_mapsTo (isCompact_cdisk x le_rfl)
      (ψ x).open_source (hψ.maps x)
  exact h.mono fun v hv => ⟨hψ.atlas, hψ.onto, hψ.partner, fun x p hp => hv x hp⟩

lemma tendsto_eval_near {l : Filter ι} {uu : ι → C(X.S, Q)} (h : Tendsto uu l (𝓝 u)) (p : X.S) :
    Tendsto (fun z : ι × X.S => uu z.1 z.2) (l ×ˢ 𝓝 p) (𝓝 (u p)) :=
  ((continuous_eval (F := C(X.S, Q))).tendsto (u, p)).comp
    ((h.comp tendsto_fst).prodMk_nhds tendsto_snd)

lemma gluedMap_zero (hβ : IsCutoff β) {v : X.S → Q} (hψ : 𝒟.GlueCharts ψ v) (p : X.S) :
    𝒟.gluedMap 0 β ψ v (𝒟.proj 0 p) = v p := gluedMap_core hβ hψ fun _ h => absurd rfl h

/-- **The convergence `(S_{c_n}, k_n, ⊕_{c_n} u_n) → (S, j, u)`.** -/
def nearFamily (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ u) (hm : ∀ x : nodalPts X, u (partner x).1 = u x.1)
    (hst : StableWith X u) {l : Filter ι} {pp : ι → NearPar X Q}
    (h : Tendsto pp l (𝓝 (0, X.j, u))) (ha : ∀ n, 𝒟.AgreesOn (pp n).2.1)
    (hc : ∀ n, 𝒟.GlueCharts ψ (pp n).2.2) : ConvergentFamily l 𝒟 Q where
  c := 0
  cc n := (pp n).1
  tendsto_c := (continuous_fst.tendsto _).comp h
  k := X.j
  kk n := (pp n).2.1
  agrees := agreesOn_j
  agrees' := ha
  tendsto_k := ((continuous_fst.comp continuous_snd).tendsto _).comp h
  u := 𝒟.gluedMap 0 β ψ u
  U n := 𝒟.gluedMap (pp n).1 β ψ (pp n).2.2
  cont := by
    have h1 := continuous_gluedMap_family (T := Unit) (H := fun _ => u) (𝒟 := 𝒟) (c := 0) hβ
      (fun _ => hψ) (fun _ h => absurd rfl h) (u.continuous.comp continuous_snd)
    exact h1.comp (continuous_const.prodMk continuous_id : Continuous fun z : 𝒟.Glued 0 => ((), z))
  core _ hp hn := core_gluedMap ((continuous_fst.tendsto _).comp h)
    (tendsto_eval_near (((continuous_snd.comp continuous_snd).tendsto _).comp h)) hβ hc hψ
    (fun _ h => absurd rfl h) hp hn
  neck _ h0 _ hV := neck_gluedMap ((continuous_fst.tendsto _).comp h)
    (tendsto_eval_near (((continuous_snd.comp continuous_snd).tendsto _).comp h)) hβ hc hψ hm h0 hV
  stable := StableWith.of_iso (X := X) (glueZeroIso agreesOn_j) hst fun p => gluedMap_zero hβ hψ p

/-- **Memoir Lemma 3.4** at the centre: isomorphisms `Φ_n` between surfaces with maps which converge to
`(S, j, M, D, u)` converge along the ultrafilter to an automorphism `g` of `(S, j, M, D, u)`. -/
theorem exists_limit_aut_of_near [T2Space Q] (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ u)
    (hm : ∀ x : nodalPts X, u (partner x).1 = u x.1) (hst : StableWith X u) (𝒰 : Ultrafilter ι)
    {pp pp' : ι → NearPar X Q} (h : Tendsto pp 𝒰 (𝓝 (0, X.j, u)))
    (h' : Tendsto pp' 𝒰 (𝓝 (0, X.j, u))) (hc : ∀ n, 𝒟.GlueCharts ψ (pp n).2.2)
    (hc' : ∀ n, 𝒟.GlueCharts ψ (pp' n).2.2) (Φ : ∀ n, NearIso 𝒟 β ψ (pp n) (pp' n)) :
    ∃ g : X.Iso X, (∀ p, u (g.φ p) = u p) ∧
      (∀ p ∉ nodalPts X, ∀ V ∈ 𝓝 (g.φ p), ∃ W ∈ 𝓝 p, ∀ᶠ n in 𝒰, ∀ y ∈ W, ∃ y' ∈ V,
        (Φ n).φ.φ (𝒟.proj (pp n).1 y) = 𝒟.proj (pp' n).1 y') ∧
      ∀ ρ' > 0, ∃ ρ > 0, ∀ x, ∀ᶠ n in 𝒰, MapsTo (Φ n).φ.φ (𝒟.neck (pp n).1 x ρ)
        (𝒟.neck (pp' n).1 (nodalMap g x) ρ') := by
  obtain ⟨φ₀, h1, h2⟩ := (nearFamily hβ hψ hm hst h (fun n => (Φ n).agrees) hc).exists_limit
    (nearFamily hβ hψ hm hst h' (fun n => (Φ n).agrees') hc') (fun n => (Φ n).φ)
    (Eventually.of_forall fun n => (Φ n).comm)
  let z : X.Iso (𝒟.glueC 0 X.j agreesOn_j) := glueZeroIso agreesOn_j
  let g : X.Iso X := (z.trans φ₀).trans z.symm
  have hg : ∀ p, 𝒟.proj 0 (g.φ p) = φ₀.φ (𝒟.proj 0 p) := fun p => z.φ.apply_symm_apply _
  have hd : ∀ p, p ∈ 𝒟.dom (0 : PlumbingPar X) := fun p x hx => absurd rfl hx
  refine ⟨g, fun p => ?_, fun p hp V hV => ?_, fun ρ' hρ' => ?_⟩
  · have h3 := h1 (𝒟.proj 0 p)
    rw [← hg] at h3
    exact (gluedMap_zero hβ hψ _).symm.trans (h3.trans (gluedMap_zero hβ hψ p))
  · exact h2.core p (hd p) hp (g.φ p) (hd _) (fun h => hp ((mem_nodalPts_iso g).1 h)) (hg p) V hV
  · obtain ⟨ρ, hρ, h3⟩ := h2.neck ρ' hρ'
    refine ⟨ρ, hρ, fun x => ?_⟩
    obtain ⟨x', -, h5, h6⟩ := h3 x rfl
    have h7 : nodalMap g x = x' := Subtype.ext (by
      have h8 : 𝒟.proj 0 (g.φ x.1) = 𝒟.proj 0 x'.1 := (hg _).trans h5
      exact ((proj_eq_iff (hd _) (hd _)).1 h8).resolve_right fun ⟨y, h⟩ => h.1 rfl)
    rw [h7]; exact h6

/-! ## 3. Propositions 3.3 and 3.5 -/

/-- The argument by contradiction, with an additional parameter `j → ∞`. -/
lemma exists_nat_near {T : Type} [TopologicalSpace T] {x : T} {P : T → ℕ → Prop}
    (h : ∀ (ι : Type) (𝒰 : Ultrafilter ι) (s : ι → T) (j : ι → ℕ), Tendsto s 𝒰 (𝓝 x) →
      Tendsto j 𝒰 atTop → (∀ i, ¬ P (s i) (j i)) → False) : ∃ j, ∀ᶠ p in 𝓝 x, P p j := by
  have key : ∀ᶠ z in 𝓝 x ×ˢ (atTop : Filter ℕ), P z.1 z.2 := by
    by_contra hcon
    have h1 : NeBot (comap (Subtype.val : {z : T × ℕ | ¬ P z.1 z.2} → _)
        (𝓝 x ×ˢ (atTop : Filter ℕ))) :=
      comap_neBot_iff_frequently.2 ((not_eventually.1 hcon).mono fun z hz => ⟨⟨z, hz⟩, rfl⟩)
    have h2 : Tendsto (Subtype.val : {z : T × ℕ | ¬ P z.1 z.2} → _)
        (Ultrafilter.of (comap (Subtype.val : {z : T × ℕ | ¬ P z.1 z.2} → _)
          (𝓝 x ×ˢ (atTop : Filter ℕ))) : Filter {z : T × ℕ | ¬ P z.1 z.2})
        (𝓝 x ×ˢ (atTop : Filter ℕ)) := tendsto_comap.mono_left (Ultrafilter.of_le _)
    exact h {z : T × ℕ | ¬ P z.1 z.2} _ (fun z => z.1.1) (fun z => z.1.2) (tendsto_fst.comp h2)
      (tendsto_snd.comp h2) fun z => z.2
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 key
  obtain ⟨j, hj⟩ := Filter.nonempty_of_mem hB
  exact ⟨j, by filter_upwards [hA] with p hp using hAB (mk_mem_prod hp hj)⟩

private lemma eventually_charts_pair (hψ : 𝒟.GlueCharts ψ u) :
    ∀ᶠ p : NearPar X Q × NearPar X Q in 𝓝 ((0, X.j, u), (0, X.j, u)),
      𝒟.GlueCharts ψ p.1.2.2 ∧ 𝒟.GlueCharts ψ p.2.2.2 := by
  have h1 : Continuous fun p : NearPar X Q × NearPar X Q => p.1.2.2 := by fun_prop
  have h2 : Continuous fun p : NearPar X Q × NearPar X Q => p.2.2.2 := by fun_prop
  exact ((h1.tendsto _).eventually (eventually_glueCharts hψ)).and
    ((h2.tendsto _).eventually (eventually_glueCharts hψ))

/-- **Memoir Proposition 3.5** for points: let `A` be a finite set of points of `S` which are not nodal,
let `V_z` be neighbourhoods of the points of `A`, and `ρ' > 0`.  There are neighbourhoods `W_z` of
the points of `A` and `ρ > 0` such that for all parameters near `(0, j, u)` every isomorphism `Φ`
satisfies `Φ(W_z) ⊆ V_{g(z)}` and `Φ(Z^{x}(ρ)) ⊆ Z^{g(x)}(ρ')` for an automorphism `g` of
`(S, j, M, D, u)`.  The set `A` is invariant under the automorphisms. -/
theorem exists_aut_near [T2Space Q] (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ u)
    (hm : ∀ x : nodalPts X, u (partner x).1 = u x.1) (hst : StableWith X u)
    {A : Set X.S} (hA : A.Finite) (hAn : ∀ z ∈ A, z ∉ nodalPts X)
    (hinv : ∀ g : X.Iso X, (∀ p, u (g.φ p) = u p) → MapsTo g.φ A A)
    {V : X.S → Set X.S} (hV : ∀ z ∈ A, V z ∈ 𝓝 z) {ρ' : ℝ} (hρ' : 0 < ρ') :
    ∃ W : X.S → Set X.S, (∀ z ∈ A, W z ∈ 𝓝 z) ∧ ∃ ρ > 0,
      ∀ᶠ p : NearPar X Q × NearPar X Q in 𝓝 ((0, X.j, u), (0, X.j, u)),
        ∀ Φ : NearIso 𝒟 β ψ p.1 p.2, ∃ g : X.Iso X, (∀ q, u (g.φ q) = u q) ∧
          (∀ z ∈ A, ∀ y ∈ W z, ∃ y' ∈ V (g.φ z), Φ.φ.φ (𝒟.proj p.1.1 y) = 𝒟.proj p.2.1 y') ∧
          ∀ x, MapsTo Φ.φ.φ (𝒟.neck p.1.1 x ρ) (𝒟.neck p.2.1 (nodalMap g x) ρ') := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E2 X.S
  choose b hb using fun z : X.S => (𝓝 z).exists_antitone_basis
  refine (exists_nat_near (x := (((0, X.j, u), (0, X.j, u)) : NearPar X Q × NearPar X Q))
    (P := fun p j => 𝒟.GlueCharts ψ p.1.2.2 ∧ 𝒟.GlueCharts ψ p.2.2.2 →
      ∀ Φ : NearIso 𝒟 β ψ p.1 p.2, ∃ g : X.Iso X, (∀ q, u (g.φ q) = u q) ∧
        (∀ z ∈ A, ∀ y ∈ b z j, ∃ y' ∈ V (g.φ z), Φ.φ.φ (𝒟.proj p.1.1 y) = 𝒟.proj p.2.1 y') ∧
        ∀ x, MapsTo Φ.φ.φ (𝒟.neck p.1.1 x (1 / ((j : ℝ) + 1))) (𝒟.neck p.2.1 (nodalMap g x) ρ'))
      ?_).elim fun j hj => ⟨fun z => b z j, fun z _ => (hb z).1.mem_of_mem trivial,
        1 / ((j : ℝ) + 1), by positivity, by
          filter_upwards [hj, eventually_charts_pair hψ] with p h1 h2 using h1 h2⟩
  intro ι 𝒰 s j hs hj hbad
  simp only [Classical.not_imp, not_forall] at hbad
  choose hc Φ hΦ using hbad
  obtain ⟨g, h0, h1, h2⟩ := exists_limit_aut_of_near hβ hψ hm hst 𝒰
    ((continuous_fst.tendsto _).comp hs) ((continuous_snd.tendsto _).comp hs) (fun n => (hc n).1)
    (fun n => (hc n).2) Φ
  have := (finite_nodalPts X).to_subtype
  have h3 : ∀ᶠ i in 𝒰, ∀ z ∈ A, ∀ y ∈ b z (j i), ∃ y' ∈ V (g.φ z),
      (Φ i).φ.φ (𝒟.proj (s i).1.1 y) = 𝒟.proj (s i).2.1 y' :=
    (eventually_all_finite hA).2 fun z hz => by
      obtain ⟨W, hW, h4⟩ := h1 z (hAn z hz) (V (g.φ z)) (hV _ (hinv g h0 hz))
      obtain ⟨k, -, hk⟩ := (hb z).1.mem_iff.1 hW
      filter_upwards [h4, hj.eventually_ge_atTop k] with i c1 c2 y hy
      exact c1 y (hk ((hb z).2 c2 hy))
  obtain ⟨ρ, hρ, h5⟩ := h2 ρ' hρ'
  have h6 : ∀ᶠ i in 𝒰, 1 / ((j i : ℝ) + 1) < ρ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hj).eventually_lt_const hρ
  obtain ⟨i, c1, c2, c3⟩ := (h3.and ((eventually_all.2 h5).and h6)).exists
  exact hΦ i ⟨g, h0, c1, fun x => (c2 x).mono_left (neck_mono x c3.le)⟩

/-- **Memoir Proposition 3.3** for compact sets: let `K_i` be finitely many compact sets of points of `S`
which are not nodal, let `V_{g,i}` be a neighbourhood of `g(K_i)` for every automorphism `g` of
`(S, j, M, D, u)`, and let `ρ < 1`.  For all parameters near `(0, j, u)` every isomorphism `Φ`
satisfies `Φ(K_i) ⊆ V_{g,i}` and `Φ(Z^{x}(ρ)) ⊆ Z^{g(x)}` for an automorphism `g`. -/
theorem exists_aut_near_compact [T2Space Q] (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ u)
    (hm : ∀ x : nodalPts X, u (partner x).1 = u x.1) (hst : StableWith X u)
    (hD : ∀ g : X.Iso X, (∀ p, u (g.φ p) = u p) → MapsDisks g 𝒟 𝒟)
    {I : Type} [Finite I] {K : I → Set X.S} (hK : ∀ i, IsCompact (K i))
    (hKn : ∀ i, ∀ p ∈ K i, p ∉ nodalPts X) {V : X.Iso X → I → Set X.S}
    (hV : ∀ g : X.Iso X, (∀ p, u (g.φ p) = u p) → ∀ i, ∀ p ∈ K i, V g i ∈ 𝓝 (g.φ p))
    {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᶠ p : NearPar X Q × NearPar X Q in 𝓝 ((0, X.j, u), (0, X.j, u)),
      ∀ Φ : NearIso 𝒟 β ψ p.1 p.2, ∃ g : X.Iso X, (∀ q, u (g.φ q) = u q) ∧
        (∀ i, ∀ y ∈ K i, ∃ y' ∈ V g i, Φ.φ.φ (𝒟.proj p.1.1 y) = 𝒟.proj p.2.1 y') ∧
        ∀ x, MapsTo Φ.φ.φ (𝒟.neck p.1.1 x ρ) (𝒟.neck p.2.1 (nodalMap g x) 1) := by
  refine (exists_nat_near (x := (((0, X.j, u), (0, X.j, u)) : NearPar X Q × NearPar X Q))
    (P := fun p _ => 𝒟.GlueCharts ψ p.1.2.2 ∧ 𝒟.GlueCharts ψ p.2.2.2 →
      ∀ Φ : NearIso 𝒟 β ψ p.1 p.2, ∃ g : X.Iso X, (∀ q, u (g.φ q) = u q) ∧
        (∀ i, ∀ y ∈ K i, ∃ y' ∈ V g i, Φ.φ.φ (𝒟.proj p.1.1 y) = 𝒟.proj p.2.1 y') ∧
        ∀ x, MapsTo Φ.φ.φ (𝒟.neck p.1.1 x ρ) (𝒟.neck p.2.1 (nodalMap g x) 1))
      ?_).elim fun j hj => by
        filter_upwards [hj, eventually_charts_pair hψ] with p h1 h2 using h1 h2
  intro ι 𝒰 s j hs hj hbad
  simp only [Classical.not_imp, not_forall] at hbad
  choose hc Φ hΦ using hbad
  obtain ⟨g, h0, h1, h2⟩ := exists_limit_aut_of_near hβ hψ hm hst 𝒰
    ((continuous_fst.tendsto _).comp hs) ((continuous_snd.tendsto _).comp hs) (fun n => (hc n).1)
    (fun n => (hc n).2) Φ
  have hfin := (finite_nodalPts X).to_subtype
  -- compact sets off the nodal points
  have key : ∀ (K V : Set X.S), IsCompact K → (∀ p ∈ K, p ∉ nodalPts X) →
      (∀ p ∈ K, V ∈ 𝓝 (g.φ p)) → ∀ᶠ n in 𝒰, ∀ y ∈ K, ∃ y' ∈ V,
        (Φ n).φ.φ (𝒟.proj (s n).1.1 y) = 𝒟.proj (s n).2.1 y' := fun K V hK hKn hV => by
    choose! W hW h4 using fun p (hp : p ∈ K) => h1 p (hKn p hp) V (hV p hp)
    obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover W hW
    filter_upwards [(eventually_all_finset t).2 fun p hp => h4 p (ht p hp)] with n hn y hy
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (htK hy)
    exact hn p hp y hyp
  have hg := hD g h0
  obtain ⟨ρ₀, hρ₀, h5⟩ := h2 1 one_pos
  -- the annuli `{ρ₀ ≤ |z_x| ≤ ρ}`
  have h6 : ∀ x : nodalPts X, ∀ᶠ n in 𝒰, ∀ y ∈ 𝒟.cdisk x ρ \ 𝒟.disk x ρ₀,
      ∃ y' ∈ 𝒟.disk (nodalMap g x) 1 \ 𝒟.cdisk (nodalMap g x) (min (ρ₀ / 2) 1),
        (Φ n).φ.φ (𝒟.proj (s n).1.1 y) = 𝒟.proj (s n).2.1 y' := fun x => by
    refine key _ _ (((isClosed_cdisk x hρ.le).sdiff (𝒟.isOpen_disk x ρ₀)).isCompact) ?_ ?_
    · rintro p ⟨hp, hp'⟩ hn
      have h7 : (⟨p, hn⟩ : nodalPts X) = x := (eq_of_nodal_mem (𝒟 := 𝒟) (y := ⟨p, hn⟩)
        (cdisk_mono hρ.le hp))
      subst h7
      exact hp' (self_mem_disk _ hρ₀)
    · rintro p ⟨hp, hp'⟩
      have h7 := hg.norm_chart_apply x (cdisk_mono hρ.le hp)
      have h8 := (hg.apply_mem_cdisk_iff x hρ.le).2 hp
      refine ((𝒟.isOpen_disk _ 1).sdiff (isClosed_cdisk _ (min_le_right _ _))).mem_nhds
        ⟨cdisk_subset_disk hρ h8, fun h => ?_⟩
      have h9 : ρ₀ ≤ ‖𝒟.chart x p‖ := by
        by_contra hcon; exact hp' ⟨hp.1, not_le.1 hcon⟩
      have := h.2.trans (min_le_left _ _)
      rw [h7] at this
      linarith
  have h7 : ∀ x : nodalPts X, ∀ᶠ n in 𝒰, ‖(s n).2.1.at' x‖ < min (ρ₀ / 2) 1 := fun x => by
    have h8 : Tendsto (fun n => (s n).2.1) 𝒰 (𝓝 (0 : PlumbingPar X)) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp hs
    have h9 := (tendsto_at h8 x).norm
    rw [show ((0 : PlumbingPar X).at' x) = 0 from rfl, norm_zero] at h9
    exact h9.eventually_lt_const (lt_min (by linarith) one_pos)
  have h8 : ∀ᶠ n in 𝒰, ∀ y : nodalPts X, ∀ p ∈ 𝒟.cdisk y ρ \ 𝒟.disk y ρ₀,
      (Φ n).φ.φ (𝒟.proj (s n).1.1 p) ∈ 𝒟.neck (s n).2.1 (nodalMap g y) 1 := by
    filter_upwards [eventually_all.2 h6, eventually_all.2 h7] with n a b y p hp
    obtain ⟨q, ⟨hq, hq'⟩, h9⟩ := a y p hp
    have hqd : q ∈ 𝒟.dom (s n).2.1 := (mem_dom_iff (disk_subset_cdisk _ _ hq)).2 fun _ => by
      by_contra hcon
      exact hq' ⟨hq.1, (not_lt.1 hcon).trans (b _).le⟩
    rw [h9]
    intro w hw
    rw [lifts_proj hqd] at hw
    rcases hw with rfl | ⟨z, hr⟩
    · exact Or.inl (disk_subset_cdisk _ _ hq)
    · have : z = nodalMap g y := eq_of_mem (disk_subset_cdisk _ _ hr.2.1) (disk_subset_cdisk _ _ hq)
      subst this
      exact Or.inr (disk_subset_cdisk _ _ hr.2.2.1)
  obtain ⟨n, a, b, c⟩ := ((eventually_all.2 fun i => key (K i) (V g i) (hK i) (hKn i)
    (hV g h0 i)).and ((eventually_all.2 h5).and h8)).exists
  refine hΦ n ⟨g, h0, a, fun x t ht => ?_⟩
  by_cases ht0 : t ∈ 𝒟.neck (s n).1.1 x ρ₀
  · exact b x ht0
  · simp only [neck, mem_ofPred_eq, not_forall] at ht0
    obtain ⟨p, hp, hp'⟩ := ht0
    obtain ⟨hpd, rfl⟩ := hp
    rcases ht p ⟨hpd, rfl⟩ with h | h
    · exact c x p ⟨h, fun h' => hp' (Or.inl (disk_subset_cdisk _ _ h'))⟩
    · have := c (partner x) p ⟨h, fun h' => hp' (Or.inr (disk_subset_cdisk _ _ h'))⟩
      rwa [nodalMap_partner, neck_partner] at this

/-! ## 4. The discs `D_z` of good data -/

namespace GoodDiscs

variable {om : SymplecticForm E Q} {δ₀ : ℝ} {α : StableMap om m 3 δ₀} (D : GoodDiscs α)

/-- The map of a stable map, as an element of `C(S, Q)`. -/
def mapC (α : StableMap om m 3 δ₀) : C(α.dom.S, Q) := ⟨α.u, α.continuous⟩

lemma glueCharts_map : D.𝒟.GlueCharts D.ψ (mapC α) where
  atlas x := (D.T.chart _).mem_maximalAtlas_of_contMDiffOn
    (D.T.smooth _ (mem_image_of_mem _ (Or.inl x.2))).smooth
    (D.T.smooth _ (mem_image_of_mem _ (Or.inl x.2))).smooth_symm
  onto x := D.T.target_univ _ (mem_image_of_mem _ (Or.inl x.2))
  partner x := by
    have h : α.u (partner x).1 = α.u x.1 := (α.matching _ _ (pair_mem x)).symm
    rw [ψ, ψ, h]
  maps x p hp := (D.nodal_image x hp.1).1

private lemma mem_disc_iff {z : α.dom.S} (hz : z ∈ D.stabSet) {s : ℝ} (hs : s ≤ D.r) {p : α.dom.S} :
    p ∈ chartDisc (D.κ z) s ↔ p ∈ (D.κ z).source ∧ ‖D.κ z p‖ ≤ s := by
  rw [mem_chartDisc_iff ((closedBall_subset_closedBall (hs.trans (D.r_le.trans one_le_two))).trans
    (D.κ_target z hz)), mem_closedBall_zero_iff]

private lemma disc_apply (g : StableMap.Iso α α) {z : α.dom.S} (hz : z ∈ D.stabSet) {p : α.dom.S}
    (hp : p ∈ chartDisc (D.κ z) D.r) :
    g.φ.φ p ∈ (D.κ (g.φ.φ z)).source ∧ ‖D.κ (g.φ.φ z) (g.φ.φ p)‖ = ‖D.κ z p‖ :=
  D.disc_invariant (D.incl g) z hz (D.stab.apply_mem g hz) p hp

/-- **Memoir Proposition 3.3**: for `s < r` and `ρ < 1` and parameters near `(0, j, u)` every isomorphism
`Φ` maps the discs `{|κ_z| ≤ s}` into `D_{g(z)}`, `z ∈ Σ`, and the necks `Z^{x}(ρ)` into the
necks `Z^{g(x)}`, for an automorphism `g` of `α`. -/
theorem proposition_3_3 [T2Space Q] (hβ : IsCutoff β) {s ρ : ℝ} (hs : s < D.r) (hρ : ρ < 1) :
    ∀ᶠ p : NearPar α.dom Q × NearPar α.dom Q in 𝓝 ((0, α.dom.j, mapC α), (0, α.dom.j, mapC α)),
      ∀ Φ : NearIso D.𝒟 β D.ψ p.1 p.2, ∃ g : StableMap.Iso α α,
        (∀ z ∈ D.stabSet, ∀ y ∈ chartDisc (D.κ z) s, ∃ y' ∈ chartDisc (D.κ (g.φ.φ z)) D.r,
          Φ.φ.φ (D.𝒟.proj p.1.1 y) = D.𝒟.proj p.2.1 y') ∧
        ∀ x, MapsTo Φ.φ.φ (D.𝒟.neck p.1.1 x ρ) (D.𝒟.neck p.2.1 (nodalMap g.φ x) 1) := by
  have := D.stab.finite.to_subtype
  have key := exists_aut_near_compact (𝒟 := D.𝒟) (u := mapC α) hβ D.glueCharts_map
    (fun x => (α.matching _ _ (pair_mem x)).symm) (stableWith_stableMap α)
    (fun g hg => D.mapsDisks ⟨g, hg⟩) (I := D.stabSet) (K := fun z => chartDisc (D.κ z.1) s)
    (fun z => isCompact_chartDisc ((closedBall_subset_closedBall
      (hs.le.trans (D.r_le.trans one_le_two))).trans (D.κ_target z.1 z.2)))
    (fun z p hp hn => disjoint_left.1 (D.κ_special z.1 z.2) ((D.mem_disc_iff z.2 hs.le).1 hp).1
      (Or.inr hn))
    (V := fun g z => (D.κ (g.φ z.1)).source ∩ D.κ (g.φ z.1) ⁻¹' ball 0 D.r)
    (fun g hg z p hp => by
      have h1 := D.disc_apply ⟨g, hg⟩ z.2 (chartDisc_mono _ hs.le hp)
      refine ((D.κ (g.φ z.1)).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨h1.1, ?_⟩
      rw [mem_preimage, mem_ball_zero_iff, h1.2]
      exact ((D.mem_disc_iff z.2 hs.le).1 hp).2.trans_lt hs) hρ
  filter_upwards [key] with p hp Φ
  obtain ⟨g, h0, h1, h2⟩ := hp Φ
  refine ⟨⟨g, h0⟩, fun z hz y hy => ?_, h2⟩
  obtain ⟨y', hy', h3⟩ := h1 ⟨z, hz⟩ y hy
  exact ⟨y', (D.mem_disc_iff (D.stab.apply_mem ⟨g, h0⟩ hz) le_rfl).2
    ⟨hy'.1, (mem_ball_zero_iff.1 hy'.2).le⟩, h3⟩

/-- **Memoir Proposition 3.5**: for `0 < s'` and `0 < ρ'` there are `s > 0` and `ρ > 0` such that for
parameters near `(0, j, u)` every isomorphism `Φ` maps the discs `{|κ_z| ≤ s}` into
`{|κ_{g(z)}| ≤ s'}`, `z ∈ Σ`, and the necks `Z^{x}(ρ)` into `Z^{g(x)}(ρ')`, for an automorphism `g`
of `α`. -/
theorem proposition_3_5 [T2Space Q] (hβ : IsCutoff β) {s' ρ' : ℝ} (hs' : 0 < s') (hsr : s' ≤ D.r)
    (hρ' : 0 < ρ') :
    ∃ s > 0, ∃ ρ > 0,
    ∀ᶠ p : NearPar α.dom Q × NearPar α.dom Q in 𝓝 ((0, α.dom.j, mapC α), (0, α.dom.j, mapC α)),
      ∀ Φ : NearIso D.𝒟 β D.ψ p.1 p.2, ∃ g : StableMap.Iso α α,
        (∀ z ∈ D.stabSet, ∀ y ∈ chartDisc (D.κ z) s, ∃ y' ∈ chartDisc (D.κ (g.φ.φ z)) s',
          Φ.φ.φ (D.𝒟.proj p.1.1 y) = D.𝒟.proj p.2.1 y') ∧
        ∀ x, MapsTo Φ.φ.φ (D.𝒟.neck p.1.1 x ρ) (D.𝒟.neck p.2.1 (nodalMap g.φ x) ρ') := by
  obtain ⟨W, hW, ρ, hρ, key⟩ := exists_aut_near (𝒟 := D.𝒟) (u := mapC α) hβ D.glueCharts_map
    (fun x => (α.matching _ _ (pair_mem x)).symm) (stableWith_stableMap α) D.stab.finite
    (fun z hz => D.stab.notMem_nodalPts hz) (fun g hg _ hz => D.stab.apply_mem ⟨g, hg⟩ hz)
    (V := fun z => chartDisc (D.κ z) s') (fun z hz => by
      filter_upwards [((D.κ z).isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := s'))).mem_nhds
        ⟨D.κ_mem z hz, by rw [mem_preimage, D.κ_zero z hz]; exact mem_ball_self hs'⟩] with y hy
      exact (D.mem_disc_iff hz hsr).2 ⟨hy.1, (mem_ball_zero_iff.1 hy.2).le⟩) hρ'
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ D.stabSet, chartDisc (D.κ z) s ⊆ W z :=
    (eventually_all_finite D.stab.finite).2 fun z hz => by
      have h2 : ContinuousAt (D.κ z).symm 0 := (D.κ z).continuousAt_symm
        (D.κ_target z hz (mem_closedBall_self zero_le_two))
      have h3 : (D.κ z).symm 0 = z := by
        rw [← D.κ_zero z hz]; exact (D.κ z).left_inv (D.κ_mem z hz)
      have h4 : (D.κ z).symm ⁻¹' W z ∈ 𝓝 (0 : ℂ) := h2 (by rw [h3]; exact hW z hz)
      obtain ⟨ε, hε, h5⟩ := nhds_basis_closedBall.mem_iff.1 h4
      filter_upwards [Ioc_mem_nhdsGT hε] with s hs
      rintro _ ⟨w, hw, rfl⟩
      exact h5 (closedBall_subset_closedBall hs.2 hw)
  obtain ⟨s, h2, hs⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨s, hs, ρ, hρ, ?_⟩
  filter_upwards [key] with p hp Φ
  obtain ⟨g, h0, h3, h4⟩ := hp Φ
  exact ⟨⟨g, h0⟩, fun z hz y hy => h3 z hz y (h2 z hz hy), h4⟩

end GoodDiscs

end GWMemoir.General
