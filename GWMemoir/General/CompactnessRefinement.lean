import GWMemoir.General.CompactnessSolutionSet
import GWMemoir.General.CompactnessSlicePoints
import GWMemoir.General.CompactnessPresentations
import GWMemoir.General.DomainFamilyFixedType
import GWMemoir.General.DeformationFlow
import GWMemoir.General.DeligneMumfordTopology

/-!
# From geometric convergence to convergence in a good family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.13, §3.1 and Proposition 4.9.

Let `J`-holomorphic stable maps `α_n` converge geometrically to `α`, and let `D` be good data at `α`.  The surfaces of the
`α_n` are, for large `n`, surfaces of the family of `D`, with parameters which tend to `0`; this change of the presentation is
`ChangesPresentations`.  The maps then meet `M_{u(z)}`, `z ∈ Σ`, in points `σ_n(z) → z`.  Diffeomorphisms which tend to the
identity move `z` to `σ_n(z)`; after a second change of the presentation, which fixes the points of `Σ`, the maps carry `z`
into `M_{u(z)}`.

* `GluedPresentation.ConvTo`: the maps converge off the nodal points, and no energy is lost in the necks.
* `ChangesPresentations`: every presentation is changed into a presentation in a given effective family.
* `GluedPresentation.ConvTo.adjust`: convergence after an adjustment by diffeomorphisms.
* **`exists_familyConvergence_of_lift`**: the same step for maps `u_n = π ∘ U_n`, where `U_n` is holomorphic for a structure on a
  second manifold.
* **`exists_familyConvergence`**, **`refinesInFamilies`**: geometric convergence implies convergence in the family of `D`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

section Presentations

variable {X : NodalSurface m} {Y : ℕ → NodalSurface m}

/-- **Convergence of maps `U_n : Y_n → Q` to `V : X → Q`** in a presentation of the surfaces `Y_n`: convergence in `C^∞` off
the nodal points, without loss of energy in the necks. -/
structure GluedPresentation.ConvTo (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (P : GluedPresentation X Y)
    (U : ∀ n, (Y n).S → Q) (V : X.S → Q) : Prop where
  conv : ∀ p, p ∉ nodalPts X → SmoothConvAt E2 E atTop (fun n p => U n (P.toY n p)) V p
  neck : ∀ x : nodalPts X, LimMass (fun ρ n => energy om J (fun z => U n (P.toY n ((P.𝒟.chart x).symm z)))
    (annulus (‖(P.c n).at' x‖ / ρ) ρ)) 0

/-- **The change of the presentation**: for every presentation of surfaces `Y_n` as glued surfaces of `X`, every small disk
structure `𝒟₁` of `X` and every effective family `J(v)` of structures, constant on the discs of `𝒟₁`, the `Y_n`, `n` large,
are glued surfaces for `𝒟₁` and the structures `J(v_n)`, with `v_n → 0`.  The change tends to the identity, so that the
convergence of maps is preserved; it fixes the points of `Z` which do not lie on the first discs. -/
def ChangesPresentations (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (m : ℕ) : Prop :=
  ∀ {X : NodalSurface m} {Y : ℕ → NodalSurface m} (P : GluedPresentation X Y) (𝒟₁ : SmallDiskStructure X) {Z : Set X.S}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Js : F → AlmostComplexStructure E2 X.S),
    Z.Finite → nodalPts X ⊆ Z → (∀ i, X.marked i ∈ Z) → Js 0 = X.j → ∀ (hJ : ∀ᶠ v in 𝓝 (0 : F), SmoothJ Js v),
    Represents Z (ksHalf Js hJ.self_of_nhds) → (∀ᶠ v in 𝓝 (0 : F), 𝒟₁.AgreesOn (Js v)) →
    ∃ (N : ℕ) (v : ℕ → F) (P₁ : GluedPresentation X fun n => Y (n + N)), P₁.𝒟 = 𝒟₁ ∧ (∀ n, P₁.k n = Js (v n)) ∧
      Tendsto v atTop (𝓝 0) ∧ (∀ z ∈ Z, z ∉ P.𝒟.union → ∀ᶠ n in atTop, P₁.toY n z = P.toY (n + N) z) ∧
      ∀ (U : ∀ n, (Y n).S → Q) (V : X.S → Q) (K : ℝ≥0∞), IsHolSeq om J U K → P.ConvTo om J U V →
        P₁.ConvTo om J (fun n => U (n + N)) V

/-- The presentation with the structures `f_n^* k_n`, for diffeomorphisms `f_n` which are the identity near the discs and at
the marked points. -/
def GluedPresentation.adjust (P : GluedPresentation X Y) (f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞)
    (k' : ℕ → AlmostComplexStructure E2 X.S) (hf : ∀ n, ∀ q ∈ P.𝒟.union, f n =ᶠ[𝓝 q] fun q => q)
    (hm : ∀ n i, f n (X.marked i) = X.marked i) (hh : ∀ n, IsHolDiffeo (f n) (k' n) (P.k n))
    (hk' : Tendsto k' atTop (𝓝 X.j)) : GluedPresentation X Y :=
  (P.toGluedSeq.adjust f k' hf hm hh hk').presentation

section Adjust

variable {P : GluedPresentation X Y} {f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
  {k' : ℕ → AlmostComplexStructure E2 X.S} (hf : ∀ n, ∀ q ∈ P.𝒟.union, f n =ᶠ[𝓝 q] fun q => q)
  (hm : ∀ n i, f n (X.marked i) = X.marked i) (hh : ∀ n, IsHolDiffeo (f n) (k' n) (P.k n))
  (hk' : Tendsto k' atTop (𝓝 X.j))

lemma GluedPresentation.toY_adjust {n : ℕ} {q : X.S} (hq : q ∈ P.𝒟.dom (P.c n)) :
    (P.adjust f k' hf hm hh hk').toY n q = P.toY n (f n q) :=
  congrArg (P.iso n).φ ((carries_of_id fun q hq => (hf n q hq).eq_of_nhds).diffeo_proj hq)

lemma GluedPresentation.ConvTo.adjust {U : ∀ n, (Y n).S → Q} {V : X.S → Q} (h : P.ConvTo om J U V)
    (hid : ∀ q, SmoothConvAt E2 E2 atTop (fun n => f n) (fun q => q) q) :
    (P.adjust f k' hf hm hh hk').ConvTo om J U V where
  conv p hp := by
    have h1 := SmoothConvAt.comp (f := fun n => f n) (g := fun q => q) (f₂ := fun n p => U n (P.toY n p)) (h.conv p hp) (hid p)
    refine h1.congr ?_ .rfl
    filter_upwards [P.eventually_mem_dom hp] with q hq
    exact congrArg (U q.1) (GluedPresentation.toY_adjust hf hm hh hk' hq)
  neck x := by
    refine (h.neck x).congr_small (fun n => monotone_neck _ (norm_nonneg _)) (fun n => monotone_neck _ (norm_nonneg _))
      one_pos fun ρ hρ hρ1 => .of_forall fun n => ?_
    refine energy_congr (isOpen_annulus _ _) fun z hz => ?_
    have hz1 : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hz.2.le.trans hρ1)
    have hd : (P.𝒟.chart x).symm z ∈ P.𝒟.cdisk x 1 := by
      rw [SmallDiskStructure.cdisk_eq_image le_rfl]; exact ⟨z, hz1, rfl⟩
    have hc : ‖(P.c n).at' x‖ < ‖z‖ := by
      refine lt_of_le_of_lt ?_ hz.1
      rw [le_div_iff₀ hρ]; exact mul_le_of_le_one_right (norm_nonneg _) hρ1
    have hq : (P.𝒟.chart x).symm z ∈ P.𝒟.dom (P.c n) := by
      rw [SmallDiskStructure.mem_dom_iff hd, (P.𝒟.chart x).right_inv (P.𝒟.target x hz1)]
      exact fun _ => hc
    have h2 := GluedPresentation.toY_adjust hf hm hh hk' hq
    rw [(hf n _ (SmallDiskStructure.mem_union.2 ⟨x, hd⟩)).eq_of_nhds] at h2
    exact congrArg (U n) h2.symm

end Adjust

end Presentations

/-! ## The exponential parameters -/

/-- Plumbing parameters `c_n → 0` are the parameters of gluing parameters `a_n → 0`. -/
lemma exists_gluingPar_seq {X : NodalSurface m} {c : ℕ → PlumbingPar X} (hc : Tendsto c atTop (𝓝 0)) :
    ∃ a : ℕ → X.nodes → ℂ, Tendsto a atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ e, gluingConst (a n e) = (c n).1 e := by
  classical
  have h1 : ∀ e, Tendsto (fun n => (c n).1 e) atTop (𝓝 0) := fun e =>
    (((continuous_apply e).comp continuous_subtype_val).tendsto (0 : PlumbingPar X)).comp hc
  have key : ∀ ε : ℝ, 0 < ε → ∀ e, ∀ᶠ n in atTop, ∃ a, gluingConst a = (c n).1 e ∧ ‖a‖ < ε := fun ε hε e => by
    have h2 : gluingConst (ε : ℂ) ≠ 0 := fun h => by
      rw [gluingConst_eq_zero_iff] at h; exact hε.ne' (by exact_mod_cast h)
    have h3 := (h1 e).norm; rw [norm_zero] at h3
    filter_upwards [h3.eventually (gt_mem_nhds (norm_pos_iff.2 h2))] with n hn using exists_gluingConst_eq hε hn
  set a : ℕ → X.nodes → ℂ := fun n e => if h : ∃ a, gluingConst a = (c n).1 e then h.choose else 0 with ha
  have hspec : ∀ n e, (∃ a, gluingConst a = (c n).1 e) → gluingConst (a n e) = (c n).1 e := fun n e h => by
    simp only [ha, dif_pos h]; exact h.choose_spec
  refine ⟨a, tendsto_pi_nhds.2 fun e => ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key ε hε e] with n ⟨b, h2, h3⟩
    have h4 := hspec n e ⟨b, h2⟩
    rw [← h2] at h4
    rw [Pi.zero_apply, dist_zero_right, gluingConst_inj h4]; exact h3
  · have := eventually_all.2 fun e => key 1 one_pos e
    filter_upwards [this] with n hn e
    obtain ⟨b, h2, -⟩ := hn e
    exact hspec n e ⟨b, h2⟩

/-- Glued surfaces with equal data are isomorphic. -/
lemma exists_iso_of_eq {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X} {c c' : PlumbingPar X}
    {k k' : AlmostComplexStructure E2 X.S} {hk : 𝒟.AgreesOn k} (hk' : 𝒟.AgreesOn k') (hc : c' = c) (h : k' = k)
    (Φ : (𝒟.glueC c k hk).Iso Y) : ∃ Φ' : (𝒟.glueC c' k' hk').Iso Y, ∀ p, Φ'.φ (𝒟.proj c' p) = Φ.φ (𝒟.proj c p) := by
  subst hc h; exact ⟨Φ, fun _ => rfl⟩

variable {δ : ℕ → ℝ}

namespace FamilyConvergence

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α} {αs : ℕ → StableMap om m 3 (δ 0)} (C : FamilyConvergence J D αs)

/-- The point of the domain of `α_n` given by a point of `S`. -/
def pt (n : ℕ) (p : α.dom.S) : (αs n).dom.S := (C.iso n).φ (D.𝒟.proj (C.a n).toPlumbing p)

/-- The presentation of the domains of the `α_n` in the family. -/
def presentation : GluedPresentation α.dom fun n => (αs n).dom :=
  let G := C.toGeometric
  ⟨G.𝒟, G.c, G.k, G.agrees, G.iso, G.c_lim, G.k_lim⟩

end FamilyConvergence

namespace GoodData

variable {α : StableMap om m 3 (δ 0)} (D : GoodData α)

/-- The special points of `α` and the points of `Σ`. -/
lemma mem_Z_iff {p : α.dom.S} : p ∈ (stabSurface α D.stabSet).Z ↔ p ∈ range α.dom.marked ∨ p ∈ D.stabSet ∨ p ∈ nodalPts α.dom := by
  rw [MarkedSurface.Z, marks_stabSurface]
  exact or_assoc

/-- **A sequence of stable maps presented in the family of `D`** whose maps converge, and which carry the points of `Σ` into
the slices, converges in the coordinates of the family, after a shift. -/
theorem exists_familyConvergence_of_presentation {αs : ℕ → StableMap om m 3 (δ 0)}
    (P : GluedPresentation α.dom fun n => (αs n).dom) (h𝒟 : P.𝒟 = D.𝒟) {v : ℕ → D.family.𝔡.E}
    (hk : ∀ n, P.k n = D.family.𝔡.j (v n)) (hv : Tendsto v atTop (𝓝 0)) (h : P.ConvTo om J (fun n => (αs n).u) α.u)
    (hs : ∀ z ∈ D.stabSet, ∀ᶠ n in atTop, (αs n).u (P.toY n z) ∈ D.T.slice (α.u z)) :
    ∃ (N : ℕ) (C : FamilyConvergence J D fun n => αs (n + N)), ∀ n, (C.a n).toPlumbing = P.c (n + N) ∧
      ∀ p, C.pt n p = P.toY (n + N) p := by
  obtain ⟨𝒟, c, k, ag, iso, c_lim, k_lim⟩ := P
  obtain rfl : 𝒟 = D.𝒟 := h𝒟
  have hc : Tendsto c atTop (𝓝 0) := by
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun e => ?_)
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ∈ nodalPts α.dom := ⟨s(x, y), he, Sym2.mem_mk_left _ _⟩
      refine (c_lim ⟨x, hx⟩).congr fun n => congrArg (c n).1 (Subtype.ext ?_)
      exact α.dom.disjoint _ (nodeOf ⟨x, hx⟩).2 _ he x (mem_nodeOf _) (Sym2.mem_mk_left _ _)
  obtain ⟨a, ha, hac⟩ := exists_gluingPar_seq hc
  set b : ℕ → D.family.Param := fun n => (a n, v n) with hb
  have hbl : Tendsto b atTop (𝓝 0) := ha.prodMk_nhds hv
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hac.and (hbl.eventually (D.family.isOpen_O.mem_nhds D.family.zero_mem)))
  have hmem : ∀ n, b (n + N) ∈ D.family.O := fun n => (hN _ (Nat.le_add_left _ _)).2
  have hsh : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hpar : ∀ n, (D.gluePar (hmem n)).toPlumbing = c (n + N) := fun n =>
    Subtype.ext (funext fun e => (hN _ (Nat.le_add_left _ _)).1 e)
  choose Φ hΦ using fun n => exists_iso_of_eq (hk := ag (n + N)) (D.agreesOn_par (hmem n)) (hpar n) (hk (n + N)).symm (iso (n + N))
  have hΦ' : ∀ n p, (Φ n).φ (D.𝒟.proj (D.gluePar (hmem n)).toPlumbing p) = (iso (n + N)).φ (D.𝒟.proj (c (n + N)) p) := hΦ
  refine ⟨N, ⟨fun n => b (n + N), hmem, hbl.comp hsh, Φ, fun p hp => ?_, fun x => ?_, fun z hz => ?_⟩,
    fun n => ⟨hpar n, hΦ' n⟩⟩
  · simp only [hΦ']
    exact (h.conv p hp).comp_index hsh
  · simp only [hΦ', hpar]
    exact (h.neck x).comp hsh
  · filter_upwards [hsh.eventually (hs z hz)] with n h1
    rw [hΦ']; exact h1

end GoodData

/-- The presentation of the domains of a geometrically convergent sequence. -/
def GeometricConvergence.presentation {αs : ℕ → StableMap om m 3 (δ 0)} {α : StableMap om m 3 (δ 0)}
    (G : GeometricConvergence J αs α) : GluedPresentation α.dom fun n => (αs n).dom :=
  ⟨G.𝒟, G.c, G.k, G.agrees, G.iso, G.c_lim, G.k_lim⟩

lemma GeometricConvergence.convTo {αs : ℕ → StableMap om m 3 (δ 0)} {α : StableMap om m 3 (δ 0)}
    (G : GeometricConvergence J αs α) : G.presentation.ConvTo om J (fun n => (αs n).u) α.u :=
  ⟨G.conv, fun x => by
    have := G.neck x
    have h1 : ∀ n, parAt x.1 (G.c n) = (G.c n).at' x := fun n => parAt_of_eq x.1 _ rfl
    simp only [h1] at this
    exact this⟩

/-- **Convergence in the family of `D` for the images of holomorphic maps.**  Let the domains of `α_n` be presented by glued
surfaces of the domain of `α`, and let `u_n = π ∘ U_n`, where the maps `U_n` into `Q₁` are `J₁`-holomorphic and converge to `V`
in the presentation, and `π : Q₁ → Q` preserves the convergence of holomorphic maps.  Then a subsequence of `α_n` converges in the family of `D`,
and the maps `U_n` converge to `V` in the presentation given by the family. -/
theorem exists_familyConvergence_of_lift [T2Space Q] {E₁ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] {Q₁ : Type} [TopologicalSpace Q₁] [ChartedSpace E₁ Q₁] [IsManifold 𝓘(ℝ, E₁) ∞ Q₁]
    {om₁ : SymplecticForm E₁ Q₁} {J₁ : AlmostComplexStructure E₁ Q₁} (hch : ChangesPresentations om₁ J₁ m)
    {αs : ℕ → StableMap om m 3 (δ 0)} {α : StableMap om m 3 (δ 0)} {U : ∀ n, (αs n).dom.S → Q₁} {V : α.dom.S → Q₁} {K : ℝ≥0∞}
    (hU : IsHolSeq om₁ J₁ U K) (P : GluedPresentation α.dom fun n => (αs n).dom) (hP0 : P.ConvTo om₁ J₁ U V) {π : Q₁ → Q}
    (hπ : ∀ {Y : ℕ → NodalSurface m} (P' : GluedPresentation α.dom Y) {W : ∀ n, (Y n).S → Q₁}, IsHolSeq om₁ J₁ W K →
      P'.ConvTo om₁ J₁ W V → P'.ConvTo om J (fun n y => π (W n y)) α.u) (hu : ∀ n y, (αs n).u y = π (U n y)) (D : GoodData α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C : FamilyConvergence J D fun n => αs (φ n),
      C.presentation.ConvTo om₁ J₁ (fun n => U (φ n)) V := by
  classical
  have hu' : ∀ n, (αs n).u = fun y => π (U n y) := fun n => funext (hu n)
  have hshift : ∀ N : ℕ, StrictMono fun n : ℕ => n + N := fun N a b h => Nat.add_lt_add_right h N
  -- the family
  set Z : Set α.dom.S := (stabSurface α D.stabSet).Z with hZ
  have hadm := admissible_stabSurface D.stab.toIsPartialStabilization
  have hZf : Z.Finite := hadm.finite.union (finite_nodalPts α.dom)
  have hnod : nodalPts α.dom ⊆ Z := fun p hp => Or.inr hp
  have hmk : ∀ i, α.dom.marked i ∈ Z := fun i => D.mem_Z_iff.2 (Or.inl ⟨i, rfl⟩)
  have hJ0 : D.family.𝔡.j 0 = α.dom.j := D.family.𝔡.j_zero
  have hJs : ∀ᶠ v in 𝓝 (0 : D.family.𝔡.E), SmoothJ D.family.𝔡.j v :=
    mem_of_superset (D.family.𝔡.isOpen_V.mem_nhds D.family.𝔡.zero_mem) fun v hv => D.family.𝔡.smooth v hv
  have hrep : Represents Z (ksHalf D.family.𝔡.j hJs.self_of_nhds) := by
    refine represents_ksHalf ?_ _ (D.family.𝔡.effective 0 D.family.𝔡.zero_mem)
    rw [hJ0]
    exact fun V hV hd => MarkedSurface.dbar_injective_of_stable (isStable_stabSurface D.stab) hV hd
  have hag : ∀ᶠ v in 𝓝 (0 : D.family.𝔡.E), D.𝒟.AgreesOn (D.family.𝔡.j v) := by
    filter_upwards [D.family.𝔡.isOpen_V.mem_nhds D.family.𝔡.zero_mem] with v hv using D.family.agrees v hv
  obtain ⟨N₁, v₁, P₁, e₁, k₁, l₁, -, c₁⟩ := hch P D.𝒟 D.family.𝔡.j hZf hnod hmk hJ0 hJs hrep hag
  have hU₁ := hU.comp fun n => n + N₁
  have hP₁ := c₁ _ _ _ hU hP0
  have hQ₁ : P₁.ConvTo om J (fun n => (αs (n + N₁)).u) α.u := by simp only [hu']; exact hπ P₁ hU₁ hP₁
  -- the points of `Σ`
  have hσ : ∀ z : α.dom.S, ∃ σ : ℕ → α.dom.S, z ∈ D.stabSet → Tendsto σ atTop (𝓝 z) ∧
      ∀ᶠ n in atTop, (αs (n + N₁)).u (P₁.toY n (σ n)) ∈ D.T.slice (α.u z) := fun z => by
    by_cases hz : z ∈ D.stabSet
    · obtain ⟨σ, h1, h2⟩ := D.toGoodDiscs.exists_slicePoints D.centre.smooth hQ₁.conv hz
      exact ⟨σ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => z, fun h => absurd h hz⟩
  choose σ hσ using hσ
  have hoffd : ∀ z ∈ D.stabSet, z ∉ D.𝒟.union := fun z hz h =>
    disjoint_left.1 D.family.off_marks h (by rw [marks_stabSurface]; exact Or.inr hz)
  have hoffm : ∀ z ∈ D.stabSet, z ∉ range α.dom.marked := fun z hz ⟨i, hi⟩ =>
    disjoint_left.1 D.stab.disjoint_special hz (Or.inl ⟨i, hi⟩)
  obtain ⟨W, hWo, hWZ, hW⟩ := D.family.𝔡.constant
  obtain ⟨f, k', f1, f2, f3, f4, f5⟩ := exists_move_finset (l := atTop) P₁.k_lim D.stabFinset
    (C := D.𝒟.union ∪ range α.dom.marked) (SmallDiskStructure.isClosed_union.union (finite_range _).isClosed)
    (fun p hp h => h.elim (hoffd p (D.stab.finite.mem_toFinset.1 hp)) (hoffm p (D.stab.finite.mem_toFinset.1 hp)))
    (fun p hp => ⟨W, hWo.mem_nhds (hWZ (D.mem_Z_iff.2 (Or.inr (Or.inl (D.stab.finite.mem_toFinset.1 hp))))), by
      filter_upwards [l₁.eventually (D.family.𝔡.isOpen_V.mem_nhds D.family.𝔡.zero_mem)] with n hn q hq
      rw [k₁]; exact hW _ hn q hq⟩)
    (σ := fun n z => σ z n) fun p hp => (hσ p (D.stab.finite.mem_toFinset.1 hp)).1
  have g1 : ∀ n, ∀ q ∈ P₁.𝒟.union, f n =ᶠ[𝓝 q] fun q => q := fun n q hq => f1 n q (Or.inl (by rwa [e₁] at hq))
  have g2 : ∀ n i, f n (α.dom.marked i) = α.dom.marked i := fun n i => (f1 n _ (Or.inr ⟨i, rfl⟩)).eq_of_nhds
  set P₂ := P₁.adjust f k' g1 g2 f4 f5 with hP₂
  have hP₂c : P₂.ConvTo om₁ J₁ (fun n => U (n + N₁)) V := hP₁.adjust g1 g2 f4 f5 f3
  -- the second change of the presentation
  obtain ⟨N₂, v₂, P₃, e₃, k₃, l₃, x₃, c₃⟩ := hch P₂ D.𝒟 D.family.𝔡.j hZf hnod hmk hJ0 hJs hrep hag
  have hP₃ := c₃ _ _ _ hU₁ hP₂c
  have hQ₃ : P₃.ConvTo om J (fun n => (αs (n + N₂ + N₁)).u) α.u := by simp only [hu']; exact hπ P₃ (hU₁.comp fun n => n + N₂) hP₃
  have hs : ∀ z ∈ D.stabSet, ∀ᶠ n in atTop, (αs (n + N₂ + N₁)).u (P₃.toY n z) ∈ D.T.slice (α.u z) := fun z hz => by
    have hsh : Tendsto (fun n => n + N₂) atTop atTop := tendsto_add_atTop_nat N₂
    have hz2 : z ∉ P₂.𝒟.union := by
      change z ∉ P₁.𝒟.union
      rw [e₁]; exact hoffd z hz
    filter_upwards [x₃ z (D.mem_Z_iff.2 (Or.inr (Or.inl hz))) hz2, hsh.eventually (hσ z hz).2,
      hsh.eventually (f2 z (D.stab.finite.mem_toFinset.2 hz))] with n h1 h2 h3
    have hdom : z ∈ P₁.𝒟.dom (P₁.c (n + N₂)) := SmallDiskStructure.mem_dom_of_not_mem fun x hx =>
      hz2 (SmallDiskStructure.mem_union.2 ⟨x, SmallDiskStructure.disk_subset_cdisk _ _ hx⟩)
    have h4 : P₂.toY (n + N₂) z = P₁.toY (n + N₂) (σ z (n + N₂)) :=
      (GluedPresentation.toY_adjust g1 g2 f4 f5 hdom).trans (by rw [h3])
    rw [h1, h4]; exact h2
  obtain ⟨N₃, C, hC⟩ := D.exists_familyConvergence_of_presentation (J := J) (αs := fun n => αs (n + N₂ + N₁)) P₃ e₃ k₃ l₃ hQ₃ hs
  have hsh₃ : Tendsto (fun n => n + N₃) atTop atTop := tendsto_add_atTop_nat N₃
  refine ⟨fun n => n + N₃ + N₂ + N₁, (hshift N₁).comp ((hshift N₂).comp (hshift N₃)), C, fun p hp => ?_, fun x => ?_⟩
  · exact ((hP₃.conv p hp).comp_index hsh₃).congr (.of_forall fun q => congrArg (U _) ((hC q.1).2 q.2)) .rfl
  · have h1 := (hP₃.neck x).comp hsh₃
    have e1 : ∀ n z, C.presentation.toY n z = P₃.toY (n + N₃) z := fun n => (hC n).2
    have e2 : ∀ n, (C.presentation.c n).at' x = (P₃.c (n + N₃)).at' x := fun n => by
      change (C.a n).toPlumbing.at' x = _
      rw [(hC n).1]
    simp only [e1, e2]
    have e3 : ∀ z, (C.presentation.𝒟.chart x).symm z = (P₃.𝒟.chart x).symm z := fun z => by rw [e₃]; rfl
    simp only [e3]
    exact h1

/-- **Geometric convergence implies convergence in the family of `D`**, for a subsequence. -/
theorem exists_familyConvergence [T2Space Q] (hch : ChangesPresentations om J m) {αs : ℕ → StableMap om m 3 (δ 0)}
    {α : StableMap om m 3 (δ 0)} {K : ℝ≥0∞} (hU : IsHolSeq om J (fun n => (αs n).u) K) (G : GeometricConvergence J αs α)
    (D : GoodData α) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (FamilyConvergence J D fun n => αs (φ n)) := by
  obtain ⟨φ, h1, C, -⟩ := exists_familyConvergence_of_lift (J := J) (V := α.u) (π := id) hch hU G.presentation G.convTo
    (fun _ _ _ h => h) (fun _ _ => rfl) D
  exact ⟨φ, h1, ⟨C⟩⟩

/-- **Geometric convergence implies convergence in good families.**  The hypotheses are the change of the presentation and the
memoir's Theorem 2.13. -/
theorem refinesInFamilies [CompactSpace Q] [T2Space Q] (hch : ChangesPresentations om J m)
    (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) :
    RefinesInFamilies om J m δ := by
  intro αs α K hU hα G
  obtain ⟨D₀⟩ := exists_goodData (prop_2_7 Unit) h213 α (IsJHolMap.contMDiff hα) h0 hmono hlt
  obtain ⟨U', a1, a2, a3, a4, hR⟩ := D₀.exists_restrict_zero_isWithinExpRadius
  obtain ⟨φ, h1, h2⟩ := exists_familyConvergence hch hU G (D₀.restrict U' a1 a2 a3 a4)
  exact ⟨φ, _, h1, hR, h2⟩

end GWMemoir.General
