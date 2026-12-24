import GWMemoir.General.BubbleTreeSphereDiscs

/-!
# The state of a bubble tree after a sphere is attached

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  Let `x` be a point of concentration in a state of a bubble tree
(`BubbleState`) and let `w : ℂ → Q` be the limit of the rescaled maps at `x`, with the points of concentration
`F ⊆ ℂ ∖ {0}` and the mass `M'` at `0`.

* `StepData`: the scales, the limit plane, the masses and the radii of the discs.
* **`StepData.newState`**: the limit map `V ⊔ w` and the points of concentration on `S ⊔ S²` form a state of
  the presentation with an attached sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ}

/-- **The data for attaching a sphere** at a point `x ∈ A`: scales `r_n`, the rescaled maps and their
limit `w`, the new masses `M₁` at the points of `A` (they change at the partner of `x`), and the radius `δ` of
the discs about the points of `F`. -/
structure StepData (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (ε : ℝ)
    {Y : ℕ → NodalSurface m} (U : ∀ n, (Y n).S → Q) (D : GluedSeq Y) (V : D.X.S → Q)
    (A : Finset D.X.S) (Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ) (M : D.X.S → ℝ≥0∞) (C : ℝ≥0∞)
    (x : D.X.S) (l : SphereScale) (r : ℕ → ℝ) (w : ℂ → Q) (F : Finset ℂ) (μ : ℂ → ℝ≥0∞) (M' : ℝ≥0∞)
    (M₁ : D.X.S → ℝ≥0∞) (δ : ℝ) : Prop where
  state : BubbleState om J ε U D V A Ψ M
  seq : IsHolSeq om J U C
  mem : x ∈ A
  sphere : SphereData om J ε (fun n z => D.pull U n ((Ψ x).symm z)) (fun n => ‖parAt x (D.c n)‖) (M x)
    r w (V x) F μ M'
  half : ∀ n, r n < 1 / 2
  par : ∀ n, l.1 * ‖parAt x (D.c n)‖ < r n
  le : ∀ q ∈ A, q ≠ x → M₁ q ≤ M q ∧ (M₁ q = 0 ∨ ENNReal.ofReal ε ≤ M₁ q)
  partner_mass : ∀ y : nodalPts D.X, (partner y).1 = x → y.1 ∈ A → LimMass (fun ρ n =>
    energy om J (fun z => D.pull U n ((Ψ y.1).symm z))
      (annulus (l.1 * ‖parAt x (D.c n)‖ / r n / ρ) ρ)) (M₁ y.1)
  other_mass : ∀ q ∈ A, q ≠ x → (∀ y : nodalPts D.X, y.1 = q → (partner y).1 ≠ x) → M₁ q = M q
  eps_pos : 0 < ε
  rad : 0 < δ ∧ δ ≤ 1
  rad_mem : ∀ p ∈ F, δ < ‖p‖ ∧ ‖p‖ + δ < 2 ∧ 1 < l.1 * (‖p‖ - δ)
  rad_disj : ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → 2 * δ < ‖p - p'‖
  zero : x ∈ nodalPts D.X ∨ M' ≠ 0 ∨
    SmoothLocConv E (fun n z => D.pull U n ((Ψ x).symm (0 + (r n : ℂ) * z))) w (univ \ F)
  stab : (∃ z z', w z ≠ w z') ∨ (x ∈ D.X.special ∧ F.Nonempty) ∨ 2 ≤ F.card ∨ (F.Nonempty ∧ M' ≠ 0)

namespace StepData

variable {ε : ℝ} {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {D : GluedSeq Y} {V : D.X.S → Q}
  {A : Finset D.X.S} {Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ} {M : D.X.S → ℝ≥0∞} {C : ℝ≥0∞}
  {x : D.X.S} {l : SphereScale} {r : ℕ → ℝ} {w : ℂ → Q} {F : Finset ℂ} {μ : ℂ → ℝ≥0∞} {M' : ℝ≥0∞}
  {M₁ : D.X.S → ℝ≥0∞} {δ : ℝ}

/-- The new presentation. -/
def seq' (T : StepData om J ε U D V A Ψ M C x l r w F μ M' M₁ δ) : GluedSeq Y :=
  D.attach l (T.state.disk x T.mem) (T.state.struct x T.mem) r T.sphere.pos T.half T.par T.sphere.r0
    T.sphere.ar0

/-- The points of concentration on `S`. -/
def oldPts (A : Finset D.X.S) (M₁ : D.X.S → ℝ≥0∞) (x : D.X.S) : Finset D.X.S := by
  classical exact (A.erase x).filter fun q => M₁ q ≠ 0

lemma mem_oldPts {q : D.X.S} : q ∈ oldPts A M₁ x ↔ q ≠ x ∧ q ∈ A ∧ M₁ q ≠ 0 := by
  classical rw [oldPts, Finset.mem_filter, Finset.mem_erase, and_assoc]

/-- The points of concentration in the plane, with `0` if there is a mass at `0`. -/
def planePts (F : Finset ℂ) (M' : ℝ≥0∞) : Finset ℂ := open Classical in if M' = 0 then F else insert 0 F

lemma mem_planePts {z : ℂ} : z ∈ planePts F M' ↔ z ∈ F ∨ (z = 0 ∧ M' ≠ 0) := by
  classical
  rw [planePts]
  split_ifs with h
  · simp [h]
  · rw [Finset.mem_insert, or_comm]; simp [h]

/-- The points of concentration on the sphere. -/
def newPts (F : Finset ℂ) (M' : ℝ≥0∞) : Finset S2 :=
  (planePts F M').map ⟨zetaS.symm, fun z z' h => by rw [← zetaS_symm_apply z, h, zetaS_symm_apply]⟩

lemma mem_newPts {s : S2} : s ∈ newPts F M' ↔ ∃ z, (z ∈ F ∨ (z = 0 ∧ M' ≠ 0)) ∧ zetaS.symm z = s := by
  rw [newPts, Finset.mem_map]
  exact ⟨fun ⟨z, h1, h2⟩ => ⟨z, mem_planePts.1 h1, h2⟩, fun ⟨z, h1, h2⟩ => ⟨z, mem_planePts.2 h1, h2⟩⟩

/-- The new points of concentration. -/
def pts (A : Finset D.X.S) (M₁ : D.X.S → ℝ≥0∞) (x : D.X.S) (F : Finset ℂ) (M' : ℝ≥0∞) :
    Finset (D.X.S ⊕ S2) := (oldPts A M₁ x).disjSum (newPts F M')

/-- The new masses. -/
def massS (μ : ℂ → ℝ≥0∞) (M' : ℝ≥0∞) (s : S2) : ℝ≥0∞ := open Classical in
  if zetaS s = 0 then M' else μ (zetaS s)

/-- The new masses. -/
def masses (M₁ : D.X.S → ℝ≥0∞) (μ : ℂ → ℝ≥0∞) (M' : ℝ≥0∞) : D.X.S ⊕ S2 → ℝ≥0∞ :=
  Sum.elim M₁ (massS μ M')

open Classical in
/-- The new discs on the sphere. -/
def discS (l : SphereScale) (δ : ℝ) (s : S2) : OpenPartialHomeomorph S2 ℂ :=
  if zetaS s = 0 then scl l zetaS else if hδ : (δ : ℂ) ≠ 0 then affChart zetaS (zetaS s) hδ else zetaS

/-- The new discs. -/
def discs (Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ) (l : SphereScale) (δ : ℝ) :
    D.X.S ⊕ S2 → OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ :=
  Sum.elim (fun q => chartInl (Ψ q)) fun s => chartInr (discS l δ s)

variable (T : StepData om J ε U D V A Ψ M C x l r w F μ M' M₁ δ)

include T

lemma delta_ne : (δ : ℂ) ≠ 0 := by exact_mod_cast T.rad.1.ne'

lemma discS_zero {s : S2} (h : zetaS s = 0) : discS l δ s = scl l zetaS := if_pos h

lemma discS_of_ne {s : S2} (h : zetaS s ≠ 0) : discS l δ s = affChart zetaS (zetaS s) T.delta_ne := by
  rw [discS, if_neg h, dif_pos T.delta_ne]

lemma ne_of_mem {p : ℂ} (hp : p ∈ F) : p ≠ 0 := fun h => by
  have := (T.rad_mem p hp).1
  rw [h, norm_zero] at this
  exact lt_asymm this T.rad.1

lemma pull_inl {n : ℕ} {q : D.X.S} (hq : (Sum.inl q : D.X.S ⊕ S2) ∈ T.seq'.𝒟.dom (T.seq'.c n)) :
    T.seq'.pull U n (Sum.inl q : D.X.S ⊕ S2) = D.pull U n q :=
  D.pull_attach_inl l _ _ r _ _ U hq

lemma pull_inr {n : ℕ} {s : S2} (hs : (Sum.inr s : D.X.S ⊕ S2) ∈ T.seq'.𝒟.dom (T.seq'.c n)) :
    T.seq'.pull U n (Sum.inr s : D.X.S ⊕ S2) = D.pull U n ((Ψ x).symm (0 + (r n : ℂ) * zetaS s)) :=
  D.pull_attach_inr l _ _ r _ _ U hs

/-- The new masses can be computed with the maps before the attachment. -/
lemma limMass_of_eq {p : D.X.S ⊕ S2} {φ : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ}
    (hφ : AttachDisk T.seq'.𝒟 p φ) {g : ℕ → ℂ → Q} {a : ℕ → ℝ} {μ₀ : ℝ≥0∞}
    (ha : ∀ n, ‖parAt (X := T.seq'.X) p (T.seq'.c n)‖ = a n)
    (hg : ∀ n z, z ≠ 0 → φ.symm z ∈ T.seq'.𝒟.dom (T.seq'.c n) → T.seq'.pull U n (φ.symm z) = g n z)
    (hm : LimMass (fun ρ n => energy om J (g n) (annulus (a n / ρ) ρ)) μ₀) :
    LimMass (T.seq'.neckEnergy om J U p φ) μ₀ := by
  have ha0 : ∀ n, 0 ≤ a n := fun n => by rw [← ha]; exact norm_nonneg _
  refine hm.congr_small (ρ₀ := 1) (fun n => monotone_neck _ (ha0 n))
    (fun n => T.seq'.monotone_neckEnergy U p φ n) one_pos fun ρ hρ hρ1 => Eventually.of_forall fun n => ?_
  change _ = energy om J _ (annulus (‖parAt (X := T.seq'.X) p (T.seq'.c n)‖ / ρ) ρ)
  rw [ha]
  refine energy_congr (isOpen_annulus _ _) fun z hz => (hg n z ?_ ?_).symm
  · exact ne_zero_of_mem_annulus (div_nonneg (ha0 n) hρ.le) hz
  · refine hφ.mem_dom (hz.2.trans_le hρ1) (Or.inl ?_)
    rw [ha]
    exact (le_div_self (ha0 n) hρ hρ1).trans_lt hz.1

lemma disk_inl {q : D.X.S} (hq : q ∈ A) (hqx : q ≠ x) :
    AttachDisk T.seq'.𝒟 (Sum.inl q : D.X.S ⊕ S2) (chartInl (Ψ q)) :=
  attachDisk_inl (T.state.disk x T.mem) hqx (T.state.disk q hq) (T.state.disj hq T.mem hqx)

lemma disk_inr {p : ℂ} (hp : p ∈ F ∨ (p = 0 ∧ M' ≠ 0)) :
    AttachDisk T.seq'.𝒟 (Sum.inr (zetaS.symm p) : D.X.S ⊕ S2) (chartInr (discS l δ (zetaS.symm p))) := by
  rcases hp with hp | ⟨rfl, -⟩
  · rw [T.discS_of_ne (by rw [zetaS_symm_apply]; exact T.ne_of_mem hp), zetaS_symm_apply]
    exact attachDisk_aff (T.state.disk x T.mem) T.rad.1 _ (T.rad_mem p hp).2.1 (T.rad_mem p hp).2.2
  · rw [T.discS_zero (zetaS_symm_apply 0)]
    exact attachDisk_zero (T.state.disk x T.mem)

lemma hol_disc (n : ℕ) :
    IsJHol J (fun z => D.pull U n ((Ψ x).symm z)) (annulus ‖parAt x (D.c n)‖ 1) :=
  (T.state.neckData T.seq T.mem).hol n

lemma par_nonneg (n : ℕ) : 0 ≤ ‖parAt x (D.c n)‖ := norm_nonneg _

/-- Convergence on the sphere. -/
lemma conv_inr {s : S2} (hs : (Sum.inr s : D.X.S ⊕ S2) ∉ pts A M₁ x F M')
    (hn : (Sum.inr s : D.X.S ⊕ S2) ∉ nodalPts (attach D.X x)) :
    SmoothConvAt E2 E atTop (T.seq'.pull U) (attachLimit V w (V x)) (Sum.inr s : D.X.S ⊕ S2) := by
  have hs1 : s ≠ inftyS := fun h => hn (inr_mem_nodalPts_iff.2 (Or.inl h))
  have hs2 : s ∈ zetaS.source := mem_zetaS_source.2 hs1
  have hs3 : s ∉ newPts F M' := fun h => hs (Finset.inr_mem_disjSum.2 h)
  have hs4 : ∀ z, zetaS s = z → ¬ (z ∈ F ∨ (z = 0 ∧ M' ≠ 0)) := fun z hz h =>
    hs3 (mem_newPts.2 ⟨z, h, by rw [← hz, zetaS.left_inv hs2]⟩)
  have hF : zetaS s ∉ F := fun h => hs4 _ rfl (Or.inl h)
  have hw : ∀ᶠ y in 𝓝 (zetaS s), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ w y :=
    Eventually.of_forall fun y => T.sphere.hol.smooth.contMDiffAt (isOpen_univ.mem_nhds trivial)
  have key : SmoothConvAt ℂ E atTop (fun n z => D.pull U n ((Ψ x).symm (0 + (r n : ℂ) * z))) w (zetaS s) := by
    by_cases h0 : zetaS s = 0
    · have hs0 : s = zeroS := by rw [← zetaS.left_inv hs2, h0]; rfl
      have hx : x ∉ nodalPts D.X := fun h => hn (inr_mem_nodalPts_iff.2 (Or.inr ⟨hs0, h⟩))
      have hM : M' = 0 := by
        by_contra h; exact hs4 0 h0 (Or.inr ⟨rfl, h⟩)
      have hc := (T.zero.resolve_left hx).resolve_left (not_not.2 hM)
      refine hc.smoothConvAt ⟨trivial, hF⟩ ?_ hw
      have hhol : ∀ n, IsJHol J (fun z => D.pull U n ((Ψ x).symm z)) (ball 0 1) := fun n =>
        ((T.state.disk x T.mem).hol_pull T.seq (T.state.struct x T.mem n) isOpen_ball subset_rfl
          fun z _ => Or.inr (parAt_of_notMem hx _)).1
      filter_upwards [tendsto_fst.eventually (T.sphere.r0.eventually (gt_mem_nhds one_pos)),
        eventually_snd (l := (atTop : Filter ℕ)) (ball_mem_nhds (zetaS s) one_pos)] with p h1 h2
      have h3 := (hhol p.1).comp_affine isOpen_ball 0 (r p.1)
      refine h3.smooth.contMDiffAt ((isOpen_ball.preimage (by fun_prop)).mem_nhds ?_)
      rw [mem_preimage, zero_add, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (T.sphere.pos _)]
      rw [h0] at h2
      have h2 : ‖p.2‖ < 1 := mem_ball_zero_iff.1 h2
      nlinarith [T.sphere.pos p.1, norm_nonneg p.2]
    · refine T.sphere.conv.smoothConvAt ⟨h0, hF⟩ ?_ hw
      have h1 : 0 < ‖zetaS s‖ := norm_pos_iff.2 h0
      have h2 : Tendsto (fun n => r n * (2 * ‖zetaS s‖)) atTop (𝓝 0) := by
        simpa using T.sphere.r0.mul_const (2 * ‖zetaS s‖)
      filter_upwards [tendsto_fst.eventually (T.sphere.ar0.eventually (gt_mem_nhds (half_pos h1))),
        tendsto_fst.eventually (h2.eventually (gt_mem_nhds one_pos)),
        eventually_snd (l := (atTop : Filter ℕ)) (ball_mem_nhds (zetaS s) (half_pos h1))] with p h3 h4 h5
      refine (T.sphere.rescaled_hol T.hol_disc p.1).smooth.contMDiffAt ((isOpen_annulus _ _).mem_nhds ?_)
      have h6 : ‖p.2 - zetaS s‖ < ‖zetaS s‖ / 2 := mem_ball_iff_norm.1 h5
      have h7 := norm_sub_norm_le p.2 (zetaS s)
      have h8 := norm_sub_norm_le (zetaS s) p.2
      rw [norm_sub_rev] at h8
      refine ⟨h3.trans (by linarith), ?_⟩
      rw [lt_div_iff₀ (T.sphere.pos _)]
      nlinarith [T.sphere.pos p.1]
  have hc : P1soHolChart (attach D.X x) (chartInr zetaS) := by
    have h3 := holChart_chartInr (k := D.X.j) (k' := jStd) holChart_zetaS
    exact ⟨h3.smooth, h3.smooth_symm, h3.holo⟩
  have hmem : (Sum.inr s : D.X.S ⊕ S2) ∈ (chartInr zetaS : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).source :=
    ⟨s, hs2, rfl⟩
  refine smoothConvAt_of_chart (X := attach D.X x) hc hmem ?_
  have e : (chartInr zetaS : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ) (Sum.inr s) = zetaS s := chartInr_apply s
  refine (e.symm ▸ key : SmoothConvAt ℂ E atTop _ w _).congr ?_ (Eventually.of_forall fun z => ?_)
  · have h1 := T.seq'.eventually_mem_dom hn
    have h2 : Tendsto (fun p : ℕ × ℂ => (p.1, (chartInr zetaS : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm p.2))
        (atTop ×ˢ 𝓝 ((chartInr zetaS : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ) (Sum.inr s)))
        (atTop ×ˢ 𝓝 (Sum.inr s)) :=
      tendsto_fst.prodMk ((OpenPartialHomeomorph.tendsto_symm _ hmem).comp tendsto_snd)
    filter_upwards [h2.eventually h1] with p hp
    exact (T.pull_inr hp).trans (congrArg (fun z => D.pull U p.1 ((Ψ x).symm (0 + (r p.1 : ℂ) * z)))
      (zetaS_symm_apply p.2))
  · exact sphereMap_zeta w (V x) z

/-- Convergence on `S`. -/
lemma conv_inl {q : D.X.S} (hq : (Sum.inl q : D.X.S ⊕ S2) ∉ pts A M₁ x F M')
    (hn : (Sum.inl q : D.X.S ⊕ S2) ∉ nodalPts (attach D.X x)) :
    SmoothConvAt E2 E atTop (T.seq'.pull U) (attachLimit V w (V x)) (Sum.inl q : D.X.S ⊕ S2) := by
  have hqx : q ≠ x := fun h => hn (inl_mem_nodalPts_iff.2 (Or.inl h))
  have hqn : q ∉ nodalPts D.X := fun h => hn (inl_mem_nodalPts_iff.2 (Or.inr h))
  have hqA : q ∉ A := fun h => by
    refine hq (Finset.inl_mem_disjSum.2 (mem_oldPts.2 ⟨hqx, h, ?_⟩))
    rw [T.other_mass q h hqx fun y hy => absurd (hy ▸ y.2) hqn]
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 T.eps_pos) (T.state.mass q h).1).ne'
  obtain ⟨φ, hφ, hp, -⟩ := p1so_exists_holChart D.X q
  have h1 := smoothConvAt_symm_chart hφ (φ.map_source hp) (by
    rw [φ.left_inv hp]; exact T.state.conv q hqA hqn)
  have hc : P1soHolChart (attach D.X x) (chartInl φ) := by
    have h3 := holChart_chartInl (k := D.X.j) (k' := jStd) ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
    exact ⟨h3.smooth, h3.smooth_symm, h3.holo⟩
  have hmem : (Sum.inl q : D.X.S ⊕ S2) ∈ (chartInl φ : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).source :=
    ⟨q, hp, rfl⟩
  refine smoothConvAt_of_chart (X := attach D.X x) hc hmem ?_
  have e : (chartInl φ : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ) (Sum.inl q) = φ q := chartInl_apply q
  refine (e.symm ▸ h1 : SmoothConvAt ℂ E atTop _ _ _).congr ?_ (Eventually.of_forall fun z => rfl)
  have h2 : Tendsto (fun p : ℕ × ℂ => (p.1, (chartInl φ : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm p.2))
      (atTop ×ˢ 𝓝 ((chartInl φ : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ) (Sum.inl q)))
      (atTop ×ˢ 𝓝 (Sum.inl q)) :=
    tendsto_fst.prodMk ((OpenPartialHomeomorph.tendsto_symm _ hmem).comp tendsto_snd)
  filter_upwards [h2.eventually (T.seq'.eventually_mem_dom hn)] with p hp using T.pull_inl hp


lemma mass_inl {q : D.X.S} (hq : q ∈ oldPts A M₁ x) :
    LimMass (T.seq'.neckEnergy om J U (Sum.inl q : D.X.S ⊕ S2) (chartInl (Ψ q))) (M₁ q) := by
  obtain ⟨hqx, hqA, hq0⟩ := mem_oldPts.1 hq
  by_cases hp : ∃ y : nodalPts D.X, y.1 = q ∧ (partner y).1 = x
  · obtain ⟨y, rfl, hy⟩ := hp
    exact T.limMass_of_eq (T.disk_inl hqA hqx) (g := fun n z => D.pull U n ((Ψ y.1).symm z))
      (fun n => norm_parAt_partner (T.sphere.pos n) (T.half n) (T.par n) hy) (fun n z _ hz => T.pull_inl hz) (T.partner_mass y hy hqA)
  · have hp' : ∀ y : nodalPts D.X, y.1 = q → (partner y).1 ≠ x := fun y h1 h2 => hp ⟨y, h1, h2⟩
    rw [T.other_mass q hqA hqx hp']
    exact T.limMass_of_eq (T.disk_inl hqA hqx) (g := fun n z => D.pull U n ((Ψ q).symm z))
      (a := fun n => ‖parAt q (D.c n)‖) (fun n => congrArg norm (parAt_inl (T.sphere.pos n) (T.half n) (T.par n) hqx hp'))
      (fun n z _ hz => T.pull_inl hz) (T.state.mass q hqA).2

lemma mass_zeroS : LimMass (T.seq'.neckEnergy om J U (Sum.inr zeroS : D.X.S ⊕ S2)
    (chartInr (scl l zetaS))) M' := by
  refine T.limMass_of_eq (attachDisk_zero (T.state.disk x T.mem))
    (g := fun n z => D.pull U n ((Ψ x).symm (0 + (r n : ℂ) * (z / l.1))))
    (a := fun n => l.1 * ‖parAt x (D.c n)‖ / r n) (fun n => norm_parAt_zero (T.sphere.pos n) (T.half n) (T.par n))
    (fun n z _ hz => ?_) (T.sphere.mass_scl T.hol_disc T.par_nonneg l)
  refine (T.pull_inr hz).trans (congrArg (fun z => D.pull U n ((Ψ x).symm (0 + (r n : ℂ) * z))) ?_)
  change zetaS ((scl l zetaS).symm z) = _
  rw [scl_symm, zetaS_symm_apply]

lemma mass_aff {p : ℂ} (hp : p ∈ F) : LimMass (T.seq'.neckEnergy om J U
    (Sum.inr (zetaS.symm p) : D.X.S ⊕ S2) (chartInr (affChart zetaS p T.delta_ne))) (μ p) := by
  have h1 : zetaS.symm p ≠ inftyS := mem_zetaS_source.1 (zetaS.map_target (mem_univ _))
  have h2 : zetaS.symm p ≠ zeroS := fun h => T.ne_of_mem hp (by
    rw [← zetaS_symm_apply p, h, zetaS_zeroS])
  have hr := T.rad_mem p hp
  refine T.limMass_of_eq (attachDisk_aff (T.state.disk x T.mem) T.rad.1 _ hr.2.1 hr.2.2)
    (g := fun n z => D.pull U n ((Ψ x).symm (0 + (r n : ℂ) * (p + (δ : ℂ) * z))))
    (a := fun n => 0) (fun n => (congrArg norm (parAt_inr (T.sphere.pos n) (T.half n) (T.par n) h1 h2)).trans norm_zero)
    (fun n z _ hz => ?_) (T.sphere.mass_aff T.hol_disc T.par_nonneg hp T.rad.1 hr.1 T.rad.2)
  exact (T.pull_inr hz).trans (congrArg (fun z => D.pull U n ((Ψ x).symm (0 + (r n : ℂ) * z)))
    (zetaS_symm_apply _))

lemma mass_base : LimMass (T.seq'.neckEnergy om J U (Sum.inl x : D.X.S ⊕ S2) (chartInl (Ψ x))) 0 := by
  refine T.limMass_of_eq (attachDisk_base (T.state.disk x T.mem))
    (g := fun n z => D.pull U n ((Ψ x).symm z))
    (a := fun n => 2 * r n) (fun n => (congrArg norm (parAt_base (T.sphere.pos n) (T.half n) (T.par n))).trans (norm_two_mul_real
      (T.sphere.pos n))) (fun n z _ hz => T.pull_inl hz) ?_
  refine T.sphere.neck.zero_of_le (ρ₀ := 1) (fun n => monotone_neck _ (T.sphere.pos n).le) one_pos
    fun ρ hρ _ => Eventually.of_forall fun n => energy_mono _ (annulus_mono ?_ le_rfl)
  exact div_le_div_of_nonneg_right (by linarith [T.sphere.pos n]) hρ.le

lemma mass_infty : LimMass (T.seq'.neckEnergy om J U (Sum.inr inftyS : D.X.S ⊕ S2)
    (chartInr (scl twoScale etaS))) 0 := by
  refine T.limMass_of_eq (attachDisk_infty (T.state.disk x T.mem))
    (g := fun n z => D.pull U n ((Ψ x).symm (0 + (r n : ℂ) * (z / 2)⁻¹)))
    (a := fun n => 2 * r n) (fun n => (congrArg norm (parAt_infty (T.sphere.pos n) (T.half n) (T.par n))).trans (norm_two_mul_real
      (T.sphere.pos n))) (fun n z h0 hz => ?_) (T.sphere.mass_infty T.hol_disc T.par_nonneg)
  refine (T.pull_inr hz).trans (congrArg (fun z => D.pull U n ((Ψ x).symm (0 + (r n : ℂ) * z))) ?_)
  change zetaS ((scl twoScale etaS).symm z) = _
  have h2 : (twoScale.1 : ℂ) = 2 := by norm_num [twoScale]
  rw [scl_symm, h2, etaS_symm_of_ne (div_ne_zero h0 two_ne_zero), zetaS_symm_apply]

lemma eps_ne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 T.eps_pos).ne'

/-- No energy is lost at the nodal points off the new points of concentration. -/
lemma neck' (ξ : nodalPts (attach D.X x)) (hξ : ξ.1 ∉ pts A M₁ x F M') :
    LimMass (T.seq'.neckEnergy om J U ξ.1 (T.seq'.𝒟.chart ξ)) 0 := by
  change LimMass (T.seq'.neckEnergy om J U ξ.1 (attachChart D.𝒟 x (Ψ x) l ξ.1)) 0
  rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
  · rw [attachChart_base]; exact T.mass_base
  · rw [attachChart_infty]; exact T.mass_infty
  · by_cases hy : y.1 = x
    · rw [attachChart_old_eq _ _ _ _ hy]
      have hM : M' = 0 := by
        by_contra h
        refine hξ ?_
        rw [nodeOld_of_eq hy]
        exact Finset.inr_mem_disjSum.2 (mem_newPts.2 ⟨0, Or.inr ⟨rfl, h⟩, rfl⟩)
      have h1 : ∀ μ₀, μ₀ = M' → LimMass (T.seq'.neckEnergy om J U (Sum.inr zeroS : D.X.S ⊕ S2)
        (chartInr (scl l zetaS))) μ₀ := fun μ₀ h => h ▸ T.mass_zeroS
      rw [nodeOld_of_eq hy]
      exact h1 0 hM.symm
    · rw [attachChart_old_ne _ _ _ _ hy]
      have hd : AttachDisk T.seq'.𝒟 (nodeOld x y).1 (chartInl (D.𝒟.chart y)) := by
        have h1 := attachDisk_nodal (𝒟 := T.seq'.𝒟) (nodeOld x y)
        have h2 : T.seq'.𝒟.chart (nodeOld x y) = chartInl (D.𝒟.chart y) := attachChart_old_ne _ _ _ _ hy
        rwa [h2] at h1
      by_cases hA : y.1 ∈ A
      · have h0 : M₁ y.1 = 0 := by
          by_contra h
          refine hξ ?_
          rw [nodeOld_of_ne hy]
          exact Finset.inl_mem_disjSum.2 (mem_oldPts.2 ⟨hy, hA, h⟩)
        by_cases hp : (partner y).1 = x
        · have h1 := T.partner_mass y hp hA
          rw [h0, (T.state.disk y.1 hA).nodal y rfl |>.symm] at h1
          refine T.limMass_of_eq hd (g := fun n z => D.pull U n ((D.𝒟.chart y).symm z))
            (fun n => ?_) (fun n z _ hz => T.pull_inl hz) h1
          rw [nodeOld_of_ne hy]; exact norm_parAt_partner (T.sphere.pos n) (T.half n) (T.par n) hp
        · have h1 := T.other_mass y.1 hA hy fun y' h => by rwa [Subtype.ext h]
          have h2 := (T.state.mass y.1 hA).1
          rw [← h1, h0] at h2
          exact absurd (le_antisymm h2 zero_le) T.eps_ne
      · have h1 := T.state.neck y hA
        by_cases hp : (partner y).1 = x
        · refine T.limMass_of_eq hd (g := fun n z => D.pull U n ((D.𝒟.chart y).symm z))
            (a := fun n => l.1 * ‖parAt x (D.c n)‖ / r n)
            (fun n => ?_) (fun n z _ hz => T.pull_inl hz) ?_
          · rw [nodeOld_of_ne hy]; exact norm_parAt_partner (T.sphere.pos n) (T.half n) (T.par n) hp
          · refine h1.zero_of_le (ρ₀ := 1) (fun n => D.monotone_neckEnergy U y.1 _ n) one_pos
              fun ρ hρ _ => ?_
            filter_upwards [T.sphere.r0.eventually (gt_mem_nhds one_pos)] with n hn
            have h2 : ‖parAt y.1 (D.c n)‖ = ‖parAt x (D.c n)‖ := by
              rw [parAt_of_eq x (D.c n) hp, parAt_of_eq y.1 (D.c n) rfl, PlumbingPar.at_partner]
            refine energy_mono _ (annulus_mono (div_le_div_of_nonneg_right ?_ hρ.le) le_rfl)
            rw [h2, le_div_iff₀ (T.sphere.pos n), mul_comm]
            exact mul_le_mul_of_nonneg_right (hn.le.trans (by linarith [l.2])) (norm_nonneg _)
        · refine T.limMass_of_eq hd (g := fun n z => D.pull U n ((D.𝒟.chart y).symm z))
            (a := fun n => ‖parAt y.1 (D.c n)‖) (fun n => ?_) (fun n z _ hz => T.pull_inl hz) h1
          rw [nodeOld_of_ne hy]
          exact congrArg norm (parAt_inl (T.sphere.pos n) (T.half n) (T.par n) hy fun y' h => by rwa [Subtype.ext h])

/-- The discs are disjoint. -/
lemma disj' : (pts A M₁ x F M' : Set (D.X.S ⊕ S2)).PairwiseDisjoint fun p =>
    (discs Ψ l δ p).symm '' closedBall 0 1 := by
  have hin : ∀ (q : D.X.S) a, a ∈ (discs Ψ l δ (Sum.inl q)).symm '' closedBall 0 1 →
      ∃ b ∈ (Ψ q).symm '' closedBall 0 1, a = Sum.inl b := by
    rintro q _ ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hir : ∀ (s : S2) a, a ∈ (discs Ψ l δ (Sum.inr s)).symm '' closedBall 0 1 →
      ∃ b ∈ (discS l δ s).symm '' closedBall 0 1, a = Sum.inr b := by
    rintro s _ ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have h0 : ∀ b ∈ (scl l zetaS).symm '' closedBall 0 1, l.1 * ‖zetaS b‖ ≤ 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [scl_symm, zetaS_symm_apply, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos l.pos,
      mul_div_cancel₀ _ l.pos.ne']
    simpa using hz
  have hp : ∀ p, ∀ b ∈ (affChart zetaS p T.delta_ne).symm '' closedBall 0 1, ‖zetaS b - p‖ ≤ δ := by
    rintro p _ ⟨z, hz, rfl⟩
    rw [affChart_symm, zetaS_symm_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos T.rad.1]
    exact mul_le_of_le_one_right T.rad.1.le (by simpa using hz)
  have h0p : ∀ p ∈ F, ∀ b, l.1 * ‖zetaS b‖ ≤ 1 → ‖zetaS b - p‖ ≤ δ → False := fun p hpF b h1 h2 => by
    have h3 := (T.rad_mem p hpF).2.2
    have h4 := norm_sub_norm_le p (zetaS b)
    rw [norm_sub_rev] at h4
    have h5 := mul_le_mul_of_nonneg_left (show ‖p‖ - δ ≤ ‖zetaS b‖ by linarith) l.pos.le
    linarith
  rintro (q | s) hq (q' | s') hq' hne
  · have h1 := mem_oldPts.1 (Finset.inl_mem_disjSum.1 hq)
    have h2 := mem_oldPts.1 (Finset.inl_mem_disjSum.1 hq')
    refine disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨b, hb, rfl⟩ := hin _ _ ha
    obtain ⟨b', hb', e⟩ := hin _ _ ha'
    cases Sum.inl_injective e
    exact disjoint_left.1 (T.state.disj h1.2.1 h2.2.1 fun h => hne (by rw [h])) hb hb'
  · refine disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨b, hb, rfl⟩ := hin _ _ ha
    obtain ⟨b', hb', e⟩ := hir _ _ ha'
    exact absurd e Sum.inl_ne_inr
  · refine disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨b, hb, rfl⟩ := hir _ _ ha
    obtain ⟨b', hb', e⟩ := hin _ _ ha'
    exact absurd e Sum.inr_ne_inl
  · obtain ⟨p, hpF, rfl⟩ := mem_newPts.1 (Finset.inr_mem_disjSum.1 hq)
    obtain ⟨p', hpF', rfl⟩ := mem_newPts.1 (Finset.inr_mem_disjSum.1 hq')
    refine disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨b, hb, rfl⟩ := hir _ _ ha
    obtain ⟨b', hb', e⟩ := hir _ _ ha'
    cases Sum.inr_injective e
    have hpp : p ≠ p' := fun h => hne (by rw [h])
    have key : ∀ p, (p ∈ F ∨ (p = 0 ∧ M' ≠ 0)) → b ∈ (discS l δ (zetaS.symm p)).symm '' closedBall 0 1 →
        (p ∈ F ∧ ‖zetaS b - p‖ ≤ δ) ∨ (p = 0 ∧ l.1 * ‖zetaS b‖ ≤ 1) := by
      rintro p (hp1 | ⟨rfl, -⟩) hb
      · rw [T.discS_of_ne (by rw [zetaS_symm_apply]; exact T.ne_of_mem hp1), zetaS_symm_apply] at hb
        exact Or.inl ⟨hp1, hp p b hb⟩
      · rw [T.discS_zero (zetaS_symm_apply 0)] at hb
        exact Or.inr ⟨rfl, h0 b hb⟩
    rcases key p hpF hb with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases key p' hpF' hb' with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · have h3 := T.rad_disj p c1 p' d1 hpp
      have h4 := norm_sub_le (zetaS b - p') (zetaS b - p)
      rw [show zetaS b - p' - (zetaS b - p) = p - p' by ring] at h4
      linarith
    · exact h0p p c1 b d2 c2
    · exact h0p p' d1 b c2 d2
    · exact hpp (c1.trans d1.symm)

/-- Stability of the components. -/
lemma stable' (p : D.X.S ⊕ S2)
    (hp : UnstableWith (attach D.X x) (pts A M₁ x F M' : Set (D.X.S ⊕ S2)) p) :
    ∃ q ∈ connectedComponent p, attachLimit V w (V x) q ≠ attachLimit V w (V x) p := by
  rcases p with q | s
  · have h1 : UnstableWith D.X A q := by
      refine UnstableWith.of_inl (x := x) (P := (A : Set D.X.S)) (Finset.finite_toSet _) (fun q' hq' => ?_) hp
      have key : q' ∈ nodalPts D.X → (Sum.inl q' : D.X.S ⊕ S2) ∈ nodalPts (attach D.X x) := fun h =>
        inl_mem_nodalPts_iff.2 (Or.inr h)
      by_cases hqx : q' = x
      · exact Or.inl (Or.inr (inl_mem_nodalPts_iff.2 (Or.inl hqx)))
      · rcases hq' with (⟨i, hi⟩ | h2) | h2
        · refine Or.inl (Or.inl ⟨i, ?_⟩)
          rw [attach_marked, hi]; exact attachPt_of_ne hqx
        · exact Or.inl (Or.inr (key h2))
        · by_cases h3 : q' ∈ nodalPts D.X
          · exact Or.inl (Or.inr (key h3))
          · refine Or.inr (Finset.inl_mem_disjSum.2 (mem_oldPts.2 ⟨hqx, h2, fun h4 => ?_⟩))
            rw [T.other_mass q' h2 hqx fun y hy => absurd (hy ▸ y.2) h3] at h4
            have h5 := (T.state.mass q' h2).1
            rw [h4] at h5
            exact T.eps_ne (le_antisymm h5 zero_le)
    obtain ⟨q', h2, h3⟩ := T.state.stable q h1
    exact ⟨Sum.inl q', by rw [sum_connectedComponent_inl]; exact mem_image_of_mem _ h2, h3⟩
  · have hcomp : ∀ s' : S2, (Sum.inr s' : D.X.S ⊕ S2) ∈ connectedComponent (Sum.inr s : D.X.S ⊕ S2) :=
      fun s' => by rw [sum_connectedComponent_inr]; exact ⟨s', rfl⟩
    have hF : ∀ p ∈ F, (Sum.inr (zetaS.symm p) : D.X.S ⊕ S2) ∈ ((attach D.X x).special ∪
        (pts A M₁ x F M' : Set (D.X.S ⊕ S2))) ∩ connectedComponent (Sum.inr s : D.X.S ⊕ S2) := fun p hp =>
      ⟨Or.inr (Finset.inr_mem_disjSum.2 (mem_newPts.2 ⟨p, Or.inl hp, rfl⟩)), hcomp _⟩
    have hI : (Sum.inr inftyS : D.X.S ⊕ S2) ∈ ((attach D.X x).special ∪
        (pts A M₁ x F M' : Set (D.X.S ⊕ S2))) ∩ connectedComponent (Sum.inr s : D.X.S ⊕ S2) :=
      ⟨Or.inl (Or.inr (inr_mem_nodalPts_iff.2 (Or.inl rfl))), hcomp _⟩
    have hne : ∀ z, (Sum.inr inftyS : D.X.S ⊕ S2) ≠ Sum.inr (zetaS.symm z) := fun z h =>
      mem_zetaS_source.1 (zetaS.map_target (mem_univ z)) (Sum.inr_injective h).symm
    have hinj : ∀ z z', z ≠ z' → (Sum.inr (zetaS.symm z) : D.X.S ⊕ S2) ≠ Sum.inr (zetaS.symm z') :=
      fun z z' h h' => h (by rw [← zetaS_symm_apply z, Sum.inr_injective h', zetaS_symm_apply])
    have hfin : (pts A M₁ x F M' : Set (D.X.S ⊕ S2)).Finite := Finset.finite_toSet _
    have h3 : ∀ z z', z ≠ z' → (Sum.inr (zetaS.symm z) : D.X.S ⊕ S2) ∈ ((attach D.X x).special ∪
        (pts A M₁ x F M' : Set (D.X.S ⊕ S2))) ∩ connectedComponent (Sum.inr s : D.X.S ⊕ S2) →
        (Sum.inr (zetaS.symm z') : D.X.S ⊕ S2) ∈ ((attach D.X x).special ∪
        (pts A M₁ x F M' : Set (D.X.S ⊕ S2))) ∩ connectedComponent (Sum.inr s : D.X.S ⊕ S2) → False :=
      fun z z' hzz hz hz' => not_unstableWith_of_three (X := attach D.X x) hfin (hne z) (hne z')
        (hinj z z' hzz) hI hz hz' hp
    rcases T.stab with ⟨z, z', hz⟩ | ⟨hx, p, hpF⟩ | hF2 | ⟨⟨p, hpF⟩, hM⟩
    · by_contra hcon
      push Not at hcon
      have h4 := (hcon _ (hcomp (zetaS.symm z))).trans (hcon _ (hcomp (zetaS.symm z'))).symm
      exact hz (by simpa only [attachLimit, Sum.elim_inr, sphereMap_zeta] using h4)
    · refine (h3 0 p (T.ne_of_mem hpF).symm ⟨Or.inl ?_, hcomp _⟩ (hF p hpF)).elim
      rcases hx with ⟨i, hi⟩ | hx
      · exact Or.inl ⟨i, by rw [attach_marked, hi, attachPt_self]; rfl⟩
      · exact Or.inr (inr_mem_nodalPts_iff.2 (Or.inr ⟨rfl, hx⟩))
    · obtain ⟨p, hp1, p', hp2, hpp⟩ := Finset.one_lt_card.1 hF2
      exact (h3 p p' hpp (hF p hp1) (hF p' hp2)).elim
    · refine (h3 0 p (T.ne_of_mem hpF).symm ⟨Or.inr ?_, hcomp _⟩ (hF p hpF)).elim
      exact Finset.inr_mem_disjSum.2 (mem_newPts.2 ⟨0, Or.inr ⟨rfl, hM⟩, rfl⟩)

/-- **The new state.** -/
theorem newState [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) :
    BubbleState om J ε U T.seq' (attachLimit V w (V x)) (pts A M₁ x F M') (discs Ψ l δ)
      (masses M₁ μ M') where
  hol := isJHolMap_attachLimit hJ x T.state.hol T.sphere.hol T.sphere.fin T.sphere.infinity
  conv p hp hn := by
    rcases p with q | s
    · exact T.conv_inl hp hn
    · exact T.conv_inr hp hn
  disk p hp := by
    rcases p with q | s
    · have h1 := mem_oldPts.1 (Finset.inl_mem_disjSum.1 hp)
      exact T.disk_inl h1.2.1 h1.1
    · obtain ⟨p, hpF, rfl⟩ := mem_newPts.1 (Finset.inr_mem_disjSum.1 hp)
      exact T.disk_inr hpF
  disj := T.disj'
  struct p hp n a ha := by
    rcases p with q | s
    · have h1 := mem_oldPts.1 (Finset.inl_mem_disjSum.1 hp)
      obtain ⟨z, hz, rfl⟩ := ha
      exact T.state.struct q h1.2.1 n _ ⟨z, hz, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := ha
      rfl
  mass p hp := by
    rcases p with q | s
    · have h1 := Finset.inl_mem_disjSum.1 hp
      have h2 := mem_oldPts.1 h1
      exact ⟨(T.le q h2.2.1 h2.1).2.resolve_left h2.2.2, T.mass_inl h1⟩
    · obtain ⟨p, hpF | ⟨rfl, hM⟩, rfl⟩ := mem_newPts.1 (Finset.inr_mem_disjSum.1 hp)
      · have h0 := T.ne_of_mem hpF
        have h1 := T.mass_aff hpF
        have e1 : masses M₁ μ M' (Sum.inr (zetaS.symm p) : D.X.S ⊕ S2) = μ p := by
          change massS μ M' _ = _
          rw [massS, zetaS_symm_apply, if_neg h0]
        have e2 : discs Ψ l δ (Sum.inr (zetaS.symm p) : D.X.S ⊕ S2) =
            chartInr (affChart zetaS p T.delta_ne) := by
          change chartInr (discS l δ _) = _
          rw [T.discS_of_ne (by rw [zetaS_symm_apply]; exact h0), zetaS_symm_apply]
        exact ⟨(T.sphere.mass p hpF).1.trans e1.symm.le, by rw [e1, e2]; exact h1⟩
      · have e1 : masses M₁ μ M' (Sum.inr (zetaS.symm 0) : D.X.S ⊕ S2) = M' := by
          change massS μ M' _ = _
          rw [massS, zetaS_symm_apply, if_pos rfl]
        have e2 : discs Ψ l δ (Sum.inr (zetaS.symm 0) : D.X.S ⊕ S2) = chartInr (scl l zetaS) := by
          change chartInr (discS l δ _) = _
          rw [T.discS_zero (zetaS_symm_apply 0)]
        exact ⟨(T.sphere.mass_zero'.resolve_left hM).trans e1.symm.le, by rw [e1, e2]; exact T.mass_zeroS⟩
  neck ξ hξ := T.neck' ξ hξ
  stable := T.stable'

end StepData

end GWMemoir.General
