import GWMemoir.General.CompactnessContractionLimits

/-!
# Transport of presentations along isomorphisms of noded surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 and Remark 4.10.  A presentation of the noded
surfaces `Y_n` as glued surfaces of `X'` is transported along an isomorphism `g : X → X'`: the coordinates at the nodal points
are composed with `g`, the structures are pulled back, and the parameters are the same.  The convergence of maps is preserved.

## Main results

* `tendsto_pushJ`: the structures `Tg ∘ k ∘ Tg⁻¹` depend continuously on `k`.
* `SmallDiskStructure.pull`: the transported coordinates.
* **`GluedPresentation.exists_transport`**: the transported presentation.
* **`GluedPresentation.ConvTo.exists_transport`**: the convergence of maps.
* **`BubbleLimit.exists_contraction`**: a sphere on which the limit is constant, and whose node is resolved in the sequence, is
  removed from the limit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter Metric Function

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X X' : NodalSurface m}

/-! ## 1. Structures -/

/-- **The push of the structures is continuous.** -/
theorem tendsto_pushJ {ι : Type*} {l : Filter ι} (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X'.S X.S ∞)
    {kk : ι → AlmostComplexStructure E2 X'.S} {k : AlmostComplexStructure E2 X'.S} (h : Tendsto kk l (𝓝 k)) :
    Tendsto (fun n => pushJ g (kk n)) l (𝓝 (pushJ g k)) := by
  refine tendsto_acs_of_pointJetConv fun x => ?_
  obtain ⟨φ, hφ, hx⟩ := exists_holChart X X.j x
  have hφs := hφ.smoothChart
  set χ := g.toHomeomorph.toOpenPartialHomeomorph.trans φ with hχ
  have hsrc : ∀ y, y ∈ χ.source ↔ g y ∈ φ.source := fun y => by
    rw [hχ, OpenPartialHomeomorph.trans_source]; simp
  have htgt : ∀ z, z ∈ χ.target ↔ z ∈ φ.target := fun z => by
    rw [hχ, OpenPartialHomeomorph.trans_target]; simp
  have hχs : SmoothChart χ :=
    ⟨fun y hy => (hφs.smooth (g y) ((hsrc y).1 hy)).comp y g.contMDiffAt,
      fun z hz => g.symm.contMDiffAt.comp z (hφs.smooth_symm z ((htgt z).1 hz))⟩
  have h1 : PointJetConv ⊤ l (fun n => readE φ (pushJ g (kk n)).J) (readE φ (pushJ g k).J) (φ x) := by
    refine (smoothConv_iff_pointJetConv.1 (smoothConv_readE h hχs ((htgt _).2 (φ.map_source hx)))).congr ?_ ?_
    · filter_upwards [tendsto_snd.eventually (φ.open_target.mem_nhds (φ.map_source hx))] with p hp
      exact readE_pushField hφs g _ hp
    · filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
      exact readE_pushField hφs g _ hz
  exact pointJetConv_readE_change hφs (smoothChart_chartAt x) hx (mem_chart_source E2 x) h1

lemma mfderiv_injective (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X'.S ∞) (q : X.S) :
    Injective (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g q) :=
  (g.mfderivToContinuousLinearEquiv (by simp) q).injective

/-- The pull back of `k'` along `g` is the structure for which `g` is holomorphic. -/
lemma pushJ_symm_eq (g : X.Iso X') {k' : AlmostComplexStructure E2 X'.S} {q : X.S} (h : k'.J (g.φ q) = X'.j.J (g.φ q)) :
    (pushJ g.φ.symm k').J q = X.j.J q := by
  ext1 v
  refine mfderiv_injective g.φ q ?_
  have h1 := congrArg (fun T : E2 →L[ℝ] E2 => T v) (isHolDiffeo_pushJ_symm g.φ k' q)
  have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T v) (g.holo q)
  rw [h] at h1
  exact h1.trans h2.symm

/-! ## 2. Coordinates -/

lemma pull_source (g : X.Iso X') (φ : OpenPartialHomeomorph X'.S ℂ) (q : X.S) :
    q ∈ (g.φ.toHomeomorph.toOpenPartialHomeomorph.trans φ).source ↔ g.φ q ∈ φ.source := by
  rw [OpenPartialHomeomorph.trans_source]; simp

lemma pull_target (g : X.Iso X') (φ : OpenPartialHomeomorph X'.S ℂ) (z : ℂ) :
    z ∈ (g.φ.toHomeomorph.toOpenPartialHomeomorph.trans φ).target ↔ z ∈ φ.target := by
  rw [OpenPartialHomeomorph.trans_target]; simp

/-- **The transported coordinates** `z_{g(x)} ∘ g`. -/
def SmallDiskStructure.pull (g : X.Iso X') (𝒟 : SmallDiskStructure X') : SmallDiskStructure X where
  chart x := g.φ.toHomeomorph.toOpenPartialHomeomorph.trans (𝒟.chart (nodalMap g x))
  hol x := iso_holChart₂ g (𝒟.hol _)
  mem x := (pull_source g _ _).2 (𝒟.mem (nodalMap g x))
  zero x := 𝒟.zero (nodalMap g x)
  target x z hz := (pull_target g _ _).2 (𝒟.target _ hz)
  disjoint x y hxy := by
    have h := 𝒟.disjoint (nodalMap g x) (nodalMap g y) fun e => hxy (nodalMap_injective g e)
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    exact disjoint_left.1 h ⟨z, hz, rfl⟩ ⟨w, hw, g.φ.symm.injective hzw⟩
  marked x i := by
    rintro ⟨z, hz, hzi⟩
    refine 𝒟.marked (nodalMap g x) i ⟨z, hz, ?_⟩
    rw [← g.marked, ← hzi]
    exact (g.φ.apply_symm_apply _).symm

variable {g : X.Iso X'} {𝒟 : SmallDiskStructure X'}

lemma mem_cdisk_pull {x : nodalPts X} {r : ℝ} {q : X.S} : q ∈ (𝒟.pull g).cdisk x r ↔ g.φ q ∈ 𝒟.cdisk (nodalMap g x) r :=
  and_congr (pull_source g _ q) Iff.rfl

lemma mapsDisks_pull : MapsDisks g (𝒟.pull g) 𝒟 := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, hx⟩ := SmallDiskStructure.mem_union.1 hp
    exact SmallDiskStructure.mem_union.2 ⟨_, mem_cdisk_pull.1 hx⟩
  · intro hq
    obtain ⟨y, hy⟩ := SmallDiskStructure.mem_union.1 hq
    obtain ⟨x, rfl⟩ := nodalMap_surjective g y
    refine ⟨g.φ.symm q, SmallDiskStructure.mem_union.2 ⟨x, mem_cdisk_pull.2 ?_⟩, g.φ.apply_symm_apply q⟩
    rw [g.φ.apply_symm_apply]; exact hy

lemma rot_pull (x : nodalPts X) : rot g (𝒟.pull g) 𝒟 x = 1 := by
  change 𝒟.chart (nodalMap g x) (g.φ (g.φ.symm ((𝒟.chart (nodalMap g x)).symm 1))) = 1
  rw [g.φ.apply_symm_apply, (𝒟.chart _).right_inv (𝒟.target _ (by simp))]

/-! ## 3. Presentations -/

namespace GluedPresentation

variable {Y : ℕ → NodalSurface m}

/-- **The transported presentation.** -/
theorem exists_transport (g : X.Iso X') (P : GluedPresentation X' Y) : ∃ R : GluedPresentation X Y,
    (∀ n p, g.φ p ∈ P.𝒟.dom (P.c n) ↔ p ∈ R.𝒟.dom (R.c n)) ∧
      (∀ n, ∀ p ∈ R.𝒟.dom (R.c n), R.toY n p = P.toY n (g.φ p)) ∧
      (∀ n x, (R.c n).at' x = (P.c n).at' (nodalMap g x)) ∧ R.𝒟 = P.𝒟.pull g := by
  choose c hc using fun n => PlumbingPar.exists_of_at (X := X) (fun x => (P.c n).at' (nodalMap g x))
    (fun x => by rw [nodalMap_partner, PlumbingPar.at_partner]) fun x => (P.c n).norm_lt _
  have ht : ∀ n, Transports g (P.𝒟.pull g) P.𝒟 (c n) (P.c n) := fun n x => by
    rw [twist, rot_pull, rot_pull, one_mul, one_mul, hc]
  have hag : ∀ n, (P.𝒟.pull g).AgreesOn (pushJ g.φ.symm (P.k n)) := fun n x q hq =>
    pushJ_symm_eq g (P.agrees n _ _ (mem_cdisk_pull.1 hq))
  have hh : ∀ n, IsHolo g (pushJ g.φ.symm (P.k n)) (P.k n) := fun n => isHolDiffeo_pushJ_symm g.φ (P.k n)
  refine ⟨{ 𝒟 := P.𝒟.pull g
            c := c
            k := fun n => pushJ g.φ.symm (P.k n)
            agrees := hag
            iso := fun n => (glueCIso (hag n) (P.agrees n) mapsDisks_pull (ht n) (hh n)).trans (P.iso n)
            c_lim := fun x => (P.c_lim (nodalMap g x)).congr fun n => (hc n x).symm
            k_lim := ?_ }, fun n p => (ht n).mem_dom_iff mapsDisks_pull p, fun n p hp => ?_, hc, rfl⟩
  · have h1 := tendsto_pushJ g.φ.symm P.k_lim
    have h2 : pushJ g.φ.symm X'.j = X.j := acs_ext fun q => pushJ_symm_eq g rfl
    rwa [h2] at h1
  · exact congrArg (P.iso n).φ (glueCIso_proj mapsDisks_pull (ht n) (hh n) hp)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-- **The transport of the convergence of maps.** -/
theorem ConvTo.exists_transport (g : X.Iso X') {P : GluedPresentation X' Y} {U : ∀ n, (Y n).S → Q} {V : X'.S → Q}
    (h : P.ConvTo om J U V) : ∃ R : GluedPresentation X Y, R.ConvTo om J U (fun q => V (g.φ q)) ∧
      ∀ n x, (R.c n).at' x = (P.c n).at' (nodalMap g x) := by
  obtain ⟨R, h1, h2, h3, h4⟩ := GluedPresentation.exists_transport g P
  refine ⟨R, ⟨fun p hp => ?_, fun x => ⟨fun ρ _ c hc => absurd hc not_lt_zero, fun ε hε => ?_⟩⟩, h3⟩
  · have hp' : g.φ p ∉ nodalPts X' := fun h => hp (by
      obtain ⟨y, hy⟩ := nodalMap_surjective g ⟨_, h⟩
      have : g.φ y.1 = g.φ p := congrArg Subtype.val hy
      exact g.φ.injective this ▸ y.2)
    have a1 : SmoothConvAt E2 E2 atTop (fun _ : ℕ => (g.φ : X.S → X'.S)) g.φ p :=
      smoothConvAt_const (Eventually.of_forall fun _ => g.φ.contMDiffAt)
    have a2 := SmoothConvAt.comp (f := fun _ => (g.φ : X.S → X'.S)) (g := g.φ) (f₂ := fun n p => U n (P.toY n p))
      (h.conv _ hp') a1
    refine a2.congr ?_ .rfl
    filter_upwards [R.eventually_mem_dom hp] with z hz
    exact congrArg (U z.1) (h2 z.1 z.2 hz)
  · obtain ⟨ρ, hρ, hr⟩ := (h.neck (nodalMap g x)).upper ε hε
    refine ⟨min 1 ρ, lt_min one_pos hρ, hr.mono fun n hn => ?_⟩
    have b0 : 0 < min 1 ρ := lt_min one_pos hρ
    have b1 : annulus (‖(R.c n).at' x‖ / min 1 ρ) (min 1 ρ) ⊆ annulus (‖(P.c n).at' (nodalMap g x)‖ / ρ) ρ := fun z hz => by
      rw [h3] at hz
      exact ⟨(div_le_div_of_nonneg_left (norm_nonneg _) b0 (min_le_right _ _)).trans_lt hz.1, hz.2.trans_le (min_le_right _ _)⟩
    have b2 : EqOn (fun z => U n (R.toY n ((R.𝒟.chart x).symm z)))
        (fun z => U n (P.toY n ((P.𝒟.chart (nodalMap g x)).symm z))) (annulus (‖(R.c n).at' x‖ / min 1 ρ) (min 1 ρ)) := by
      intro z hz
      have c1 : ‖z‖ < 1 := hz.2.trans_le (min_le_left _ _)
      have c2 : ‖(R.c n).at' x‖ < ‖z‖ := by
        refine lt_of_le_of_lt ?_ hz.1
        rw [le_div_iff₀ b0]
        exact mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)
      have c3 : (R.𝒟.chart x).symm z ∈ R.𝒟.dom (R.c n) := SmallDiskStructure.pt_mem_dom c2 c1.le
      have c4 : (R.𝒟.chart x).symm z = g.φ.symm ((P.𝒟.chart (nodalMap g x)).symm z) := by rw [h4]; rfl
      change U n (R.toY n ((R.𝒟.chart x).symm z)) = _
      rw [h2 n _ c3, c4, g.φ.apply_symm_apply]
    change energy om J _ _ < ε
    rw [energy_congr (isOpen_annulus _ _) b2]
    exact (energy_mono _ b1).trans_lt hn

/-- The convergence of maps, for the presentation of a sequence. -/
lemma _root_.GWMemoir.General.BubbleLimit.convTo {D : GluedSeq Y} {U : ∀ n, (Y n).S → Q} {V : D.X.S → Q}
    (h : BubbleLimit om J U D V) : D.presentation.ConvTo om J U V where
  conv := h.conv
  neck x := by
    have := h.neck x
    unfold GluedSeq.neckEnergy at this
    simp only [parAt_of_eq x.1 _ (y := x) rfl] at this
    exact this

/-- **The contraction of a sphere** of the limit surface, on which the limit map is constant and whose node is resolved in
the surfaces of the sequence. -/
theorem _root_.GWMemoir.General.BubbleLimit.exists_contraction [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    {D : GluedSeq Y} {U : ∀ n, (Y n).S → Q} {C : ℝ≥0∞} (hU : IsHolSeq om J U C) {V : D.X.S → Q}
    (hB : BubbleLimit om J U D V) {x : X.S} (g : (attach X x).Iso D.X)
    (h0 : ∀ n, (D.c n).at' (nodalMap g (nodeBase X x)) ≠ 0)
    (hconst : ∀ s s' : S2, V (g.φ (Sum.inr s : X.S ⊕ S2)) = V (g.φ (Sum.inr s' : X.S ⊕ S2))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : GluedPresentation X fun n => Y (φ n),
      BubbleLimit om J (fun n => U (φ n)) R.toGluedSeq (fun q => V (g.φ (Sum.inl q : X.S ⊕ S2))) := by
  obtain ⟨P, hP, hPc⟩ := hB.convTo.exists_transport g
  have hW : IsJHolMap J (attach X x) fun q => V (g.φ q) := fun φ hφ =>
    (hB.hol _ (iso_holChart₂ g.symm hφ)).mono fun z hz => (pull_target g.symm φ z).2 hz
  obtain ⟨N, P₁, R, ψ, hcl, hdet, hψ, hk⟩ := P.exists_detaches fun n => by rw [hPc]; exact h0 n
  have hU' : IsHolSeq om J (Y := fun n => Y (n + N)) (fun n => U (n + N)) C := hU.comp (· + N)
  obtain ⟨φ, hφ, h1⟩ := hdet.exists_bubbleLimit hJ hU' hW ((hP.shift N).of_closeTo hcl hU'.hol) hconst hψ hk
  exact ⟨fun n => φ n + N, fun a b hab => Nat.add_lt_add_right (hφ hab) N, (R.toGluedSeq.comp hφ).presentation, h1⟩

end GluedPresentation

end GWMemoir.General
