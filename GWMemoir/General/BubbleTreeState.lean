import GWMemoir.General.BubbleTreeSphereGluing
import GWMemoir.General.BubbleTreeScales

/-!
# Sequences of glued surfaces and the state of a bubble tree

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Proposition 4.9 and Remark 4.10 (pp. 103–104).  A sequence of noded surfaces `Y_n` is presented
as glued surfaces: `Y_n` is isomorphic to `S_{c_n}` with the structure `k_n`, where `c_n → 0` are gluing
parameters of one noded surface `(S, j, M, D)` with a small disk structure, and `k_n → j` agree with `j` on
the discs.  Pseudoholomorphic maps `U_n : Y_n → Q` of bounded energy are read on `S`.

* `GluedSeq Y`, `GluedSeq.pull`: the presentation, and the maps `U_n` read on `S`.
* `IsHolSeq om J U C`: `U_n` is `J`-holomorphic of energy at most `C`.
* `GluedSeq.hol_pull`: the maps read in holomorphic charts.
* **`BubbleState`**: a stage of the construction of the limit: a limit map `V` on `S`, a finite set `A`
  of points where energy is lost, with masses at least `ε`, and vanishing masses at the nodes off `A`.
* **`BubbleState.neckData`**: the maps near a point of `A`.
* `affChart φ p hs`: the coordinate `(φ - p) / s`; `LimMass.congr_small`: masses on small discs.
* `GluedSeq.adjust`: the presentation with the structures `f_n^* k_n`, `f_n` the identity near the discs.
* **`BubbleState.recentre`**: a change of the centre at a point of `A` which is not special.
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
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}
variable {m : ℕ}

/-! ## 1. Sequences of glued surfaces -/

/-- **A presentation of a sequence of noded surfaces by glued surfaces** `S_{c_n}` with `c_n → 0` and
structures `k_n → j` which agree with `j` on the discs. -/
structure GluedSeq (Y : ℕ → NodalSurface m) where
  X : NodalSurface m
  𝒟 : SmallDiskStructure X
  c : ℕ → PlumbingPar X
  k : ℕ → AlmostComplexStructure E2 X.S
  agrees : ∀ n, 𝒟.AgreesOn (k n)
  iso : ∀ n, (𝒟.glueC (c n) (k n) (agrees n)).Iso (Y n)
  c_lim : ∀ x, Tendsto (fun n => (c n).at' x) atTop (𝓝 0)
  k_lim : Tendsto k atTop (𝓝 X.j)

/-- **A sequence of `J`-holomorphic maps** `U_n : Y_n → Q` with energy at most `C` in every holomorphic
chart, with equal values at the nodal pairs. -/
structure IsHolSeq (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) {Y : ℕ → NodalSurface m}
    (U : ∀ n, (Y n).S → Q) (C : ℝ≥0∞) : Prop where
  ne_top : C ≠ ⊤
  hol : ∀ n φ, P1soHolChart (Y n) φ → IsJHol J (fun z => U n (φ.symm z)) φ.target
  energy_le : ∀ n φ, P1soHolChart (Y n) φ → energy om J (fun z => U n (φ.symm z)) φ.target ≤ C
  matching : ∀ n (y : nodalPts (Y n)), U n y.1 = U n (partner y).1

lemma IsHolSeq.comp {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {C : ℝ≥0∞}
    (h : IsHolSeq om J U C) (φ : ℕ → ℕ) :
    IsHolSeq om J (Y := fun n => Y (φ n)) (fun n => U (φ n)) C :=
  ⟨h.ne_top, fun n => h.hol (φ n), fun n => h.energy_le (φ n), fun n => h.matching (φ n)⟩

namespace GluedSeq

variable {Y : ℕ → NodalSurface m}

/-- A subsequence. -/
def comp (D : GluedSeq Y) {φ : ℕ → ℕ} (hφ : StrictMono φ) : GluedSeq fun n => Y (φ n) where
  X := D.X
  𝒟 := D.𝒟
  c n := D.c (φ n)
  k n := D.k (φ n)
  agrees n := D.agrees (φ n)
  iso n := D.iso (φ n)
  c_lim x := (D.c_lim x).comp hφ.tendsto_atTop
  k_lim := D.k_lim.comp hφ.tendsto_atTop

variable (D : GluedSeq Y)

/-- The point of `Y_n` given by a point of `S`. -/
def toY (n : ℕ) (p : D.X.S) : (Y n).S := (D.iso n).φ (D.𝒟.proj (D.c n) p)

/-- The maps `U_n` read on `S`. -/
def pull (U : ∀ n, (Y n).S → Q) (n : ℕ) (p : D.X.S) : Q := U n (D.toY n p)

lemma pull_comp {φ : ℕ → ℕ} (hφ : StrictMono φ) (U : ∀ n, (Y n).S → Q) (n : ℕ) (p : D.X.S) :
    (D.comp hφ).pull (fun n => U (φ n)) n p = D.pull U (φ n) p := rfl

variable {D}

/-- **The maps in a holomorphic chart of `(S, k_n)`** are `J`-holomorphic of energy at most `C` on an open
set which is mapped injectively into the glued surface. -/
theorem hol_pull {U : ∀ n, (Y n).S → Q} {C : ℝ≥0∞} (hU : IsHolSeq om J U C) {n : ℕ}
    {φ : OpenPartialHomeomorph D.X.S ℂ} (hφ : P1soHolChart (withJ D.X (D.k n)) φ) {O : Set ℂ}
    (hO : IsOpen O) (hOt : O ⊆ φ.target) (hd : ∀ z ∈ O, φ.symm z ∈ D.𝒟.dom (D.c n))
    (hi : InjOn (fun z => D.𝒟.proj (D.c n) (φ.symm z)) O) :
    IsJHol J (fun z => D.pull U n (φ.symm z)) O ∧
      energy om J (fun z => D.pull U n (φ.symm z)) O ≤ C := by
  have hW : IsOpen (φ.source ∩ φ ⁻¹' O) := φ.isOpen_inter_preimage hO
  set φ₁ := φ.restrOpen _ hW with hφ₁
  have s1 : ∀ p ∈ φ₁.source, p ∈ φ.source ∧ φ p ∈ O := fun p hp => hp.2
  have hφ₁h : P1soHolChart (withJ D.X (D.k n)) φ₁ :=
    SmallDiskStructure.P1soHolChart_restrOpen hφ hW
  have hd' : φ₁.source ⊆ D.𝒟.dom (D.c n) := fun p hp => by
    have := hd _ (s1 p hp).2; rwa [φ.left_inv (s1 p hp).1] at this
  have hi' : InjOn (D.𝒟.proj (D.c n)) φ₁.source := fun p hp q hq hpq => by
    have h1 : D.𝒟.proj (D.c n) (φ.symm (φ p)) = D.𝒟.proj (D.c n) (φ.symm (φ q)) := by
      rw [φ.left_inv (s1 p hp).1, φ.left_inv (s1 q hq).1]; exact hpq
    exact φ.injOn (s1 p hp).1 (s1 q hq).1 (hi (s1 p hp).2 (s1 q hq).2 h1)
  have h1 := SmallDiskStructure.pushChart_hol (𝒟 := D.𝒟) (c := D.c n) hd' hi' (D.agrees n) hφ₁h
  have h2 := iso_holChart₂ (D.iso n).symm h1
  set χ := (D.iso n).symm.φ.toHomeomorph.toOpenPartialHomeomorph.trans
    (SmallDiskStructure.pushChart φ₁ hd' hi') with hχ
  have h3 : O ⊆ χ.target := fun z hz => by
    rw [hχ, OpenPartialHomeomorph.trans_target]
    refine ⟨?_, trivial⟩
    change z ∈ (SmallDiskStructure.pushChart φ₁ hd' hi').target
    rw [SmallDiskStructure.pushChart_target]
    exact ⟨hOt hz, φ.map_target (hOt hz), by rw [mem_preimage, φ.right_inv (hOt hz)]; exact hz⟩
  exact ⟨(hU.hol n χ h2).mono h3, (energy_mono _ h3).trans (hU.energy_le n χ h2)⟩

end GluedSeq

/-! ## 2. Discs in the glued surface -/

section Discs

variable {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {x : X.S} {ψ : OpenPartialHomeomorph X.S ℂ}
  {c : PlumbingPar X}

/-- The disc at `x` is mapped injectively into the glued surface. -/
lemma AttachDisk.injOn (h : AttachDisk 𝒟 x ψ) :
    InjOn (fun z => 𝒟.proj c (ψ.symm z)) {z | ‖z‖ < 1 ∧ ψ.symm z ∈ 𝒟.dom c} := by
  rintro z ⟨hz, hzd⟩ z' ⟨hz', hzd'⟩ hzz
  have h6 : z ∈ closedBall (0 : ℂ) 1 := by simpa using hz.le
  have h6' : z' ∈ closedBall (0 : ℂ) 1 := by simpa using hz'.le
  rcases (SmallDiskStructure.proj_eq_iff hzd hzd').1 hzz with h7 | ⟨y, h7⟩
  · exact ψ.symm.injOn (h.target h6) (h.target h6') h7
  · have b1 : y.1 = x := by
      by_contra h9
      exact disjoint_left.1 (h.disjoint _ h9) (SmallDiskStructure.disk_subset_cdisk _ _ h7.2.1)
        ⟨_, h6, rfl⟩
    have b2 : (partner y).1 = x := by
      by_contra h9
      exact disjoint_left.1 (h.disjoint _ h9) (SmallDiskStructure.disk_subset_cdisk _ _ h7.2.2.1)
        ⟨_, h6', rfl⟩
    exact absurd b2 (partner_ne_of_eq b1)

lemma AttachDisk.mem_dom (h : AttachDisk 𝒟 x ψ) {z : ℂ} (hz : ‖z‖ < 1)
    (hz' : ‖parAt x c‖ < ‖z‖ ∨ parAt x c = 0) : ψ.symm z ∈ 𝒟.dom c :=
  psi_symm_mem_dom h hz fun y hy h0 => by
    rw [parAt_of_eq x c hy] at hz'
    exact hz'.resolve_right h0

lemma mem_unit_disc (ψ : OpenPartialHomeomorph X.S ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ψ.symm z ∈ ψ.symm '' closedBall 0 1 := ⟨z, by simpa using hz, rfl⟩

/-- The point `x` is the only nodal point in its disc. -/
lemma AttachDisk.notMem_nodalPts (h : AttachDisk 𝒟 x ψ) {q : X.S} (hq : q ∈ ψ.symm '' closedBall 0 1)
    (hqx : q ≠ x) : q ∉ nodalPts X := fun hn =>
  disjoint_left.1 (h.disjoint ⟨q, hn⟩ hqx) (SmallDiskStructure.self_mem_cdisk _ zero_le_one) hq

/-- The discs of the small disk structure. -/
lemma attachDisk_nodal (y : nodalPts X) : AttachDisk 𝒟 y.1 (𝒟.chart y) where
  hol := 𝒟.hol y
  mem := 𝒟.mem y
  zero := 𝒟.zero y
  target := 𝒟.target y
  nodal y' hy' := by rw [Subtype.ext hy']
  disjoint y' hy' := disjoint_left.2 fun q hq hq' => by
    obtain ⟨z, hz, rfl⟩ := hq'
    refine hy' (congrArg Subtype.val (SmallDiskStructure.eq_of_mem hq ⟨?_, ?_⟩))
    · exact (𝒟.chart y).map_target (𝒟.target y hz)
    · rw [(𝒟.chart y).right_inv (𝒟.target y hz)]; simpa using hz
  marked i _ hi := by
    obtain ⟨z, hz, hzi⟩ := hi
    have h1 : X.marked i ∈ 𝒟.cdisk y 1 := by
      rw [← hzi]
      refine ⟨(𝒟.chart y).map_target (𝒟.target y hz), ?_⟩
      rw [(𝒟.chart y).right_inv (𝒟.target y hz)]; simpa using hz
    exact SmallDiskStructure.marked_not_mem y i h1

lemma AttachDisk.symm_zero (h : AttachDisk 𝒟 x ψ) : ψ.symm 0 = x := by
  rw [← h.zero, ψ.left_inv h.mem]

lemma AttachDisk.symm_ne (h : AttachDisk 𝒟 x ψ) {z : ℂ} (hz : ‖z‖ ≤ 1) (h0 : z ≠ 0) :
    ψ.symm z ≠ x := fun hx => h0 (by
  rw [← ψ.right_inv (h.target (by simpa using hz) : z ∈ ψ.target), hx, h.zero])

end Discs

/-! ## 3. Convergence in charts -/

section Conv

variable {X : NodalSurface m} {φ : OpenPartialHomeomorph X.S ℂ} {ι : Type*} {l : Filter ι}
  {f : ι → X.S → Q} {g : X.S → Q}

lemma smoothConvAt_symm_chart (hφ : P1soHolChart X φ) {z : ℂ} (hz : z ∈ φ.target)
    (h : SmoothConvAt E2 E l f g (φ.symm z)) :
    SmoothConvAt ℂ E l (fun n z => f n (φ.symm z)) (fun z => g (φ.symm z)) z :=
  SmoothConvAt.comp (f₂ := f) (g₂ := g) (f := fun _ => φ.symm) (g := φ.symm) h
    (smoothConvAt_const (by
      filter_upwards [φ.open_target.mem_nhds hz] with w hw using hφ.smooth_symm w hw))

lemma smoothConvAt_of_chart (hφ : P1soHolChart X φ) {p : X.S} (hp : p ∈ φ.source)
    (h : SmoothConvAt ℂ E l (fun n z => f n (φ.symm z)) (fun z => g (φ.symm z)) (φ p)) :
    SmoothConvAt E2 E l f g p := by
  have h1 := SmoothConvAt.comp (E₁ := E2) (f₂ := fun n z => f n (φ.symm z))
    (g₂ := fun z => g (φ.symm z)) (f := fun _ => φ) (g := φ) (x := p) h
    (smoothConvAt_const (by
      filter_upwards [φ.open_source.mem_nhds hp] with w hw using hφ.smooth w hw))
  refine h1.congr ?_ ?_
  · filter_upwards [eventually_snd (l := l) (φ.open_source.mem_nhds hp)] with q hq
    change f q.1 q.2 = f q.1 (φ.symm (φ q.2))
    rw [φ.left_inv hq]
  · filter_upwards [φ.open_source.mem_nhds hp] with q hq
    rw [φ.left_inv hq]

end Conv

/-! ## 4. The state of a bubble tree -/

/-- `u : S → Q` is `J`-holomorphic. -/
def IsJHolMap (J : AlmostComplexStructure E Q) (X : NodalSurface m) (u : X.S → Q) : Prop :=
  ∀ φ, P1soHolChart X φ → IsJHol J (fun z => u (φ.symm z)) φ.target

/-- The component of `x` is not stable, if the points of `P` are counted as special points. -/
def UnstableWith (X : NodalSurface m) (P : Set X.S) (x : X.S) : Prop :=
  (SimplyConnectedSpace (connectedComponent x) ∧
      ((X.special ∪ P) ∩ connectedComponent x).ncard ≤ 2) ∨
    ((∀ (y : connectedComponent x) (a b : FundamentalGroup (connectedComponent x) y),
        a * b = b * a) ∧ (X.special ∪ P) ∩ connectedComponent x = ∅)

lemma unstableWith_empty {X : NodalSurface m} {x : X.S} :
    UnstableWith X ∅ x ↔ X.IsUnstableComponent x := by
  rw [UnstableWith, union_empty]; rfl

/-- The energy of the maps in the neck `|c_x| / ρ < |z| < ρ` at `x`, or in the disc of radius `ρ`, if `x` is
not a nodal point or `c_x = 0`. -/
def GluedSeq.neckEnergy {Y : ℕ → NodalSurface m} (D : GluedSeq Y) (om : SymplecticForm E Q)
    (J : AlmostComplexStructure E Q) (U : ∀ n, (Y n).S → Q) (x : D.X.S)
    (ψ : OpenPartialHomeomorph D.X.S ℂ) (ρ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  energy om J (fun z => D.pull U n (ψ.symm z)) (annulus (‖parAt x (D.c n)‖ / ρ) ρ)

/-- **The state of a bubble tree**: a `J`-holomorphic map `V` on `S` and a finite set `A ⊆ S`, with disjoint
discs `Ψ p` at its points, such that the maps `U_n` converge to `V` off `A` and the nodal points; at the
points of `A` the energy `M p ≥ ε` is lost, and at the nodal points off `A` no energy is lost.  The
components on which `V` is constant are stable, if the points of `A` are counted as special. -/
structure BubbleState (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (ε : ℝ)
    {Y : ℕ → NodalSurface m} (U : ∀ n, (Y n).S → Q) (D : GluedSeq Y) (V : D.X.S → Q)
    (A : Finset D.X.S) (Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ) (M : D.X.S → ℝ≥0∞) : Prop where
  hol : IsJHolMap J D.X V
  conv : ∀ p, p ∉ A → p ∉ nodalPts D.X → SmoothConvAt E2 E atTop (D.pull U) V p
  disk : ∀ p ∈ A, AttachDisk D.𝒟 p (Ψ p)
  disj : (A : Set D.X.S).PairwiseDisjoint fun p => (Ψ p).symm '' closedBall 0 1
  struct : ∀ p ∈ A, ∀ n, ∀ q ∈ (Ψ p).symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q
  mass : ∀ p ∈ A, ENNReal.ofReal ε ≤ M p ∧ LimMass (D.neckEnergy om J U p (Ψ p)) (M p)
  neck : ∀ y : nodalPts D.X, y.1 ∉ A → LimMass (D.neckEnergy om J U y.1 (D.𝒟.chart y)) 0
  stable : ∀ x, UnstableWith D.X A x → ∃ y ∈ connectedComponent x, V y ≠ V x

lemma tendsto_parAt {Y : ℕ → NodalSurface m} (D : GluedSeq Y) (x : D.X.S) :
    Tendsto (fun n => parAt x (D.c n)) atTop (𝓝 0) := by
  by_cases h : x ∈ nodalPts D.X
  · have : (fun n => parAt x (D.c n)) = fun n => (D.c n).at' ⟨x, h⟩ :=
      funext fun n => parAt_of_eq x _ (y := ⟨x, h⟩) rfl
    rw [this]; exact D.c_lim _
  · have : (fun n => parAt x (D.c n)) = fun _ => 0 := funext fun n => dif_neg h
    rw [this]; exact tendsto_const_nhds

/-- A holomorphic chart of `(S, j)` on which `k = j` is a holomorphic chart of `(S, k)`. -/
lemma AttachDisk.holChart_ball {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {x : X.S}
    {ψ : OpenPartialHomeomorph X.S ℂ} (h : AttachDisk 𝒟 x ψ) {k : AlmostComplexStructure E2 X.S}
    (hk : ∀ q ∈ ψ.symm '' closedBall 0 1, k.J q = X.j.J q) :
    ∃ ψ' : OpenPartialHomeomorph X.S ℂ, P1soHolChart (withJ X k) ψ' ∧ ball 0 1 ⊆ ψ'.target ∧
      ∀ z, ψ'.symm z = ψ.symm z := by
  have hO := ψ.isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := 1))
  refine ⟨ψ.restrOpen _ hO, holChart_withJ (SmallDiskStructure.P1soHolChart_restrOpen h.hol hO)
    fun q hq => hk q (h.norm_image.2 ⟨hq.1, by simpa using (mem_ball_zero_iff.1 hq.2.2).le⟩),
    fun z hz => ?_, fun _ => rfl⟩
  have h5 := h.target (ball_subset_closedBall hz)
  exact ⟨h5, ψ.map_target h5, by rw [mem_preimage, ψ.right_inv h5]; exact hz⟩

/-- **The maps in the disc at a point `x`**: they are holomorphic of energy at most `C` on the annulus
`|c_x| < |z| < 1`, and on the whole disc if `c_x = 0`. -/
theorem AttachDisk.hol_pull {Y : ℕ → NodalSurface m} {D : GluedSeq Y} {U : ∀ n, (Y n).S → Q} {C : ℝ≥0∞}
    (hU : IsHolSeq om J U C) {x : D.X.S} {ψ : OpenPartialHomeomorph D.X.S ℂ}
    (h : AttachDisk D.𝒟 x ψ) {n : ℕ}
    (hk : ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) {O : Set ℂ} (hO : IsOpen O)
    (hO1 : O ⊆ ball 0 1) (hO2 : ∀ z ∈ O, ‖parAt x (D.c n)‖ < ‖z‖ ∨ parAt x (D.c n) = 0) :
    IsJHol J (fun z => D.pull U n (ψ.symm z)) O ∧
      energy om J (fun z => D.pull U n (ψ.symm z)) O ≤ C := by
  obtain ⟨ψ', h1, h2, h3⟩ := h.holChart_ball hk
  have h4 : ∀ z ∈ O, ψ'.symm z ∈ D.𝒟.dom (D.c n) := fun z hz => by
    rw [h3]; exact h.mem_dom (by simpa using hO1 hz) (hO2 z hz)
  have h5 := GluedSeq.hol_pull hU h1 hO (hO1.trans h2) h4 (fun z hz z' hz' hzz => by
    simp only [h3] at hzz h4
    exact h.injOn ⟨by simpa using hO1 hz, h4 z hz⟩ ⟨by simpa using hO1 hz', h4 z' hz'⟩ hzz)
  simpa only [h3] using h5

namespace BubbleState

variable {ε : ℝ} {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {D : GluedSeq Y} {V : D.X.S → Q}
  {A : Finset D.X.S} {Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ} {M : D.X.S → ℝ≥0∞} {C : ℝ≥0∞}

/-- A subsequence of a state. -/
lemma comp (h : BubbleState om J ε U D V A Ψ M) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    BubbleState om J ε (fun n => U (φ n)) (D.comp hφ) V A Ψ M where
  hol := h.hol
  conv p hp hn := (h.conv p hp hn).comp_index hφ.tendsto_atTop
  disk := h.disk
  disj := h.disj
  struct p hp n := h.struct p hp (φ n)
  mass p hp := ⟨(h.mass p hp).1, (h.mass p hp).2.comp hφ.tendsto_atTop⟩
  neck y hy := (h.neck y hy).comp hφ.tendsto_atTop
  stable := h.stable

/-- **The maps near a point of `A`.** -/
theorem neckData (h : BubbleState om J ε U D V A Ψ M) (hU : IsHolSeq om J U C) {x : D.X.S}
    (hx : x ∈ A) : BubbleNeckData om J (fun n z => D.pull U n ((Ψ x).symm z))
      (fun n => ‖parAt x (D.c n)‖) 1 (fun z => V ((Ψ x).symm z)) (M x) := by
  have hd := h.disk x hx
  have key : ∀ n, IsJHol J (fun z => D.pull U n ((Ψ x).symm z)) (annulus ‖parAt x (D.c n)‖ 1) ∧
      energy om J (fun z => D.pull U n ((Ψ x).symm z)) (annulus ‖parAt x (D.c n)‖ 1) ≤ C := fun n =>
    hd.hol_pull hU (h.struct x hx n) (isOpen_annulus _ _)
      (fun z hz => by simpa using hz.2) fun z hz => Or.inl hz.1
  have hsub : ball (0 : ℂ) 1 ⊆ (Ψ x).target := ball_subset_closedBall.trans hd.target
  refine ⟨one_pos, fun n => norm_nonneg _, by simpa using (tendsto_parAt D x).norm,
    fun n => (key n).1, ⟨C, hU.ne_top, fun n => (key n).2⟩, (h.hol _ hd.hol).mono hsub, ?_,
    (h.mass x hx).2⟩
  refine smoothLocConv_of_smoothConvAt (isOpen_ball.sdiff isClosed_singleton) fun z hz => ?_
  have hz1 : ‖z‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hz.1).le
  have hzx := hd.symm_ne hz1 hz.2
  refine smoothConvAt_symm_chart hd.hol (hsub hz.1) (h.conv _ (fun hA => ?_)
    (hd.notMem_nodalPts (mem_unit_disc _ hz1) hzx))
  have h1 := h.disk _ hA
  refine disjoint_left.1 (h.disj hx hA hzx.symm) (mem_unit_disc _ hz1) ?_
  exact ⟨0, by simp, h1.symm_zero⟩

end BubbleState

/-! ## 5. Masses which are read on small discs -/

/-- Two families of energies which agree for small radii have the same limit mass. -/
lemma LimMass.congr_small {e e' : ℝ → ℕ → ℝ≥0∞} {μ : ℝ≥0∞} (h : LimMass e μ)
    (he : ∀ k, Monotone fun ρ => e ρ k) (he' : ∀ k, Monotone fun ρ => e' ρ k) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (heq : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ᶠ k in atTop, e ρ k = e' ρ k) : LimMass e' μ := by
  refine h.congr (fun ρ hρ => ⟨min ρ ρ₀, lt_min hρ hρ₀, ?_⟩) fun ρ hρ => ⟨min ρ ρ₀, lt_min hρ hρ₀, ?_⟩
  · filter_upwards [heq _ (lt_min hρ hρ₀) (min_le_right _ _)] with k hk
    rw [hk]; exact he' k (min_le_left _ _)
  · filter_upwards [heq _ (lt_min hρ hρ₀) (min_le_right _ _)] with k hk
    rw [← hk]; exact he k (min_le_left _ _)

lemma GluedSeq.monotone_neckEnergy {Y : ℕ → NodalSurface m} (D : GluedSeq Y) (U : ∀ n, (Y n).S → Q)
    (x : D.X.S) (ψ : OpenPartialHomeomorph D.X.S ℂ) (n : ℕ) :
    Monotone fun ρ => D.neckEnergy om J U x ψ ρ n := monotone_neck _ (norm_nonneg _)

/-! ## 6. A change of the coordinates -/

section Aff

/-- The affine map `z ↦ (z - p) / s`. -/
def affHomeo (p : ℂ) {s : ℂ} (hs : s ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := s⁻¹ * (z - p)
  invFun z := p + s * z
  left_inv z := by
    change p + s * (s⁻¹ * (z - p)) = z
    rw [mul_inv_cancel_left₀ hs]; ring
  right_inv z := by
    change s⁻¹ * (p + s * z - p) = z
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hs]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The coordinate `(φ - p) / s`. -/
def affChart {M : Type} [TopologicalSpace M] (φ : OpenPartialHomeomorph M ℂ) (p : ℂ) {s : ℂ}
    (hs : s ≠ 0) : OpenPartialHomeomorph M ℂ := φ.trans (affHomeo p hs).toOpenPartialHomeomorph

variable {M : Type} [TopologicalSpace M] {φ : OpenPartialHomeomorph M ℂ} {p s : ℂ} (hs : s ≠ 0)

@[simp] lemma affChart_apply (q : M) : affChart φ p hs q = s⁻¹ * (φ q - p) := rfl

@[simp] lemma affChart_symm (z : ℂ) : (affChart φ p hs).symm z = φ.symm (p + s * z) := rfl

@[simp] lemma affChart_source : (affChart φ p hs).source = φ.source := by simp [affChart]

lemma mem_affChart_target {z : ℂ} : z ∈ (affChart φ p hs).target ↔ p + s * z ∈ φ.target := by
  rw [affChart, OpenPartialHomeomorph.trans_target]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

lemma holChart_affChart {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S}
    {φ : OpenPartialHomeomorph X.S ℂ} (h : HolChart k φ) : HolChart k (affChart φ p hs) := by
  have h1 : ContDiff ℝ ∞ (affHomeo p hs) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const) : ContDiff ℝ ∞ fun z : ℂ => s⁻¹ * (z - p))
  have h2 : ContDiff ℝ ∞ (affHomeo p hs).symm :=
    (contDiff_const.add (contDiff_const.mul contDiff_id) : ContDiff ℝ ∞ fun z : ℂ => p + s * z)
  have h3 := holChart_trans (X := X) (k := k) h.smoothChart (affHomeo p hs) h1 h2 fun z hz v => by
    have hd : ∀ v, fderiv ℝ (affHomeo p hs) z v = s⁻¹ * v := fun v => by
      have h2 : HasFDerivAt (affHomeo p hs) (((ContinuousLinearMap.mul ℝ ℂ) s⁻¹).comp
          (ContinuousLinearMap.id ℝ ℂ)) z :=
        ((ContinuousLinearMap.mul ℝ ℂ) s⁻¹).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)
      rw [h2.fderiv]; rfl
    rw [hd, hd, readE_of_holChart h hz, nodeBel_Jc_apply]; ring
  exact ⟨h3.smooth, h3.smooth_symm, h3.holo⟩

end Aff

/-- A smaller disc at a point which is not nodal. -/
lemma AttachDisk.aff {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {x : X.S}
    {ψ : OpenPartialHomeomorph X.S ℂ} (h : AttachDisk 𝒟 x ψ) (hx : x ∉ nodalPts X) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ ≤ 1) : AttachDisk 𝒟 x (affChart ψ 0 hs) ∧
      (affChart ψ 0 hs).symm '' closedBall 0 1 ⊆ ψ.symm '' closedBall 0 ‖s‖ := by
  have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 + s * z ∈ closedBall (0 : ℂ) ‖s‖ := fun z hz => by
    rw [zero_add, mem_closedBall_zero_iff, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using hz)
  have h2 : closedBall (0 : ℂ) ‖s‖ ⊆ closedBall 0 1 := closedBall_subset_closedBall hs1
  have h3 : (affChart ψ 0 hs).symm '' closedBall 0 1 ⊆ ψ.symm '' closedBall 0 ‖s‖ := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨_, h1 z hz, rfl⟩
  have h4 := h3.trans (image_mono h2)
  have h5 := holChart_affChart (p := 0) hs (⟨h.hol.smooth, h.hol.smooth_symm, h.hol.holo⟩ : HolChart X.j ψ)
  refine ⟨⟨⟨h5.smooth, h5.smooth_symm, h5.holo⟩, by rw [affChart_source]; exact h.mem, ?_,
    fun z hz => (mem_affChart_target hs).2 (h.target (h2 (h1 z hz))),
    fun y hy => absurd (hy ▸ y.2) hx, fun y hy => (h.disjoint y hy).mono_right h4,
    fun i hi hmem => h.marked i hi (h4 hmem)⟩, h3⟩
  rw [affChart_apply, h.zero, sub_zero, mul_zero]

/-! ## 7. A change of the structures by diffeomorphisms -/

section Adjust

variable {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X}
  {f : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}

/-- A diffeomorphism which is the identity on the discs is compatible with the identifications. -/
lemma carries_of_id (hf : ∀ q ∈ 𝒟.union, f q = q) :
    GluingRel.Carries (𝒟.plumb c) (𝒟.plumb c) f := by
  have h1 : ∀ p, f p ∈ 𝒟.union → f p = p := fun p hp => f.injective (hf _ hp)
  have h2 : ∀ p x, p ∈ 𝒟.disk x 1 → p ∈ 𝒟.union := fun p x hp =>
    SmallDiskStructure.mem_union.2 ⟨x, SmallDiskStructure.disk_subset_cdisk _ _ hp⟩
  constructor
  · intro p
    change f p ∈ 𝒟.dom c ↔ p ∈ 𝒟.dom c
    by_cases hp : p ∈ 𝒟.union
    · rw [hf p hp]
    · have hp' : f p ∉ 𝒟.union := fun h => hp (h1 p h ▸ h)
      exact iff_of_true (SmallDiskStructure.mem_dom_of_not_mem fun x hx => hp' (h2 _ x hx))
        (SmallDiskStructure.mem_dom_of_not_mem fun x hx => hp (h2 _ x hx))
  · rintro p q
    constructor
    · rintro ⟨x, hx⟩
      rw [h1 p (h2 _ x hx.2.1), h1 q (h2 _ _ hx.2.2.1)] at hx
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [hf p (h2 _ x hx.2.1), hf q (h2 _ _ hx.2.2.1)]; exact hx

/-- The isomorphism of glued surfaces given by a holomorphic diffeomorphism which is the identity on the
discs and at the marked points. -/
def adjustIso (hf : ∀ q ∈ 𝒟.union, f q = q) (hm : ∀ i, f (X.marked i) = X.marked i)
    {k k' : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) (hk' : 𝒟.AgreesOn k')
    (hh : IsHolDiffeo f k' k) : (𝒟.glueC c k' hk').Iso (𝒟.glueC c k hk) where
  φ := (carries_of_id hf).diffeo
  holo x := (carries_of_id hf).diffeo_holo (SmallDiskStructure.invariant_plumb hk')
    (SmallDiskStructure.invariant_plumb hk) (fun p _ => hh p) x
  marked i := ((carries_of_id hf).diffeo_proj (SmallDiskStructure.marked_mem_dom i)).trans
    (congrArg _ (hm i))
  nodes := by
    have h1 : ∀ y : nodalPts X, c.at' y = 0 → (carries_of_id (c := c) hf).diffeo (𝒟.proj c y.1) =
        𝒟.proj c y.1 := fun y hy => by
      have h2 : y.1 ∈ 𝒟.union :=
        SmallDiskStructure.mem_union.2 ⟨y, SmallDiskStructure.self_mem_cdisk _ zero_le_one⟩
      exact ((carries_of_id hf).diffeo_proj ((SmallDiskStructure.nodal_mem_dom_iff y).2 hy)).trans
        (congrArg _ (hf _ h2))
    have h3 : ∀ y : nodalPts X, c.at' y = 0 → Sym2.map (carries_of_id (c := c) hf).diffeo
        s(𝒟.proj c y.1, 𝒟.proj c (partner y).1) = s(𝒟.proj c y.1, 𝒟.proj c (partner y).1) :=
      fun y hy => (Sym2.map_mk _ _ _).trans (congrArg₂ (fun a b => s(a, b)) (h1 y hy)
        (h1 (partner y) (by rw [PlumbingPar.at_partner]; exact hy)))
    ext e
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, h3 y hy⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, h3 y hy⟩

end Adjust

/-- **The presentation with other structures** `k'_n = f_n^* k_n`, where the diffeomorphisms `f_n` are the
identity near the discs and at the marked points. -/
abbrev GluedSeq.adjust {Y : ℕ → NodalSurface m} (D : GluedSeq Y)
    (f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) D.X.S D.X.S ∞) (k' : ℕ → AlmostComplexStructure E2 D.X.S)
    (hf : ∀ n, ∀ q ∈ D.𝒟.union, f n =ᶠ[𝓝 q] fun q => q) (hm : ∀ n i, f n (D.X.marked i) = D.X.marked i)
    (hh : ∀ n, IsHolDiffeo (f n) (k' n) (D.k n)) (hk' : Tendsto k' atTop (𝓝 D.X.j)) : GluedSeq Y where
  X := D.X
  𝒟 := D.𝒟
  c := D.c
  k := k'
  agrees n x p hp := ((hh n).eq_of_id (hf n p (SmallDiskStructure.mem_union.2 ⟨x, hp⟩))).trans
    (D.agrees n x p hp)
  iso n := (adjustIso (fun q hq => (hf n q hq).eq_of_nhds) (hm n) (D.agrees n)
    (fun x p hp => ((hh n).eq_of_id (hf n p (SmallDiskStructure.mem_union.2 ⟨x, hp⟩))).trans
    (D.agrees n x p hp)) (hh n)).trans (D.iso n)
  c_lim := D.c_lim
  k_lim := hk'

lemma GluedSeq.pull_adjust {Y : ℕ → NodalSurface m} (D : GluedSeq Y)
    {f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) D.X.S D.X.S ∞} {k' : ℕ → AlmostComplexStructure E2 D.X.S}
    (hf : ∀ n, ∀ q ∈ D.𝒟.union, f n =ᶠ[𝓝 q] fun q => q) (hm : ∀ n i, f n (D.X.marked i) = D.X.marked i)
    (hh : ∀ n, IsHolDiffeo (f n) (k' n) (D.k n)) (hk' : Tendsto k' atTop (𝓝 D.X.j))
    (U : ∀ n, (Y n).S → Q) {n : ℕ} {q : D.X.S} (hq : q ∈ D.𝒟.dom (D.c n)) :
    (D.adjust f k' hf hm hh hk').pull U n q = D.pull U n (f n q) :=
  congrArg (fun p => U n ((D.iso n).φ p)) ((carries_of_id fun q hq => (hf n q hq).eq_of_nhds).diffeo_proj hq)

/-- Near a point which is not nodal nothing is removed. -/
lemma GluedSeq.eventually_mem_dom {Y : ℕ → NodalSurface m} (D : GluedSeq Y) {p : D.X.S}
    (hp : p ∉ nodalPts D.X) : ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 ∈ D.𝒟.dom (D.c z.1) := by
  have h1 : Tendsto D.c atTop (𝓝 0) := by
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun e => ?_)
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ nodalPts D.X := ⟨s(a, b), he, Sym2.mem_mk_left _ _⟩
      have h2 := D.c_lim ⟨a, ha⟩
      have h3 : (partner ⟨a, ha⟩).1 = b := by
        have h4 : (nodeOf ⟨a, ha⟩).1 = s(a, b) :=
          D.X.disjoint _ (nodeOf ⟨a, ha⟩).2 _ he a (mem_nodeOf _) (Sym2.mem_mk_left _ _)
        rw [nodeOf_eq] at h4
        exact (Sym2.congr_right.1 h4)
      refine h2.congr fun n => ?_
      have h4 : nodeOf ⟨a, ha⟩ = ⟨s(a, b), he⟩ :=
        Subtype.ext (by rw [nodeOf_eq, h3])
      change (D.c n).1 (nodeOf ⟨a, ha⟩) = _
      rw [h4]
  have h2 : p ∈ D.𝒟.dom 0 := fun x h0 => absurd rfl h0
  exact (h1.prodMap tendsto_id).eventually (by
    have := SmallDiskStructure.eventually_mem_dom h2 hp
    rwa [nhds_prod_eq] at this)

/-! ## 8. A change of the centre -/

/-- The index shift. -/
lemma strictMono_shift (N : ℕ) : StrictMono fun n : ℕ => n + N := fun _ _ h => Nat.add_lt_add_right h N

namespace BubbleState

variable {ε : ℝ} {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {D : GluedSeq Y} {V : D.X.S → Q}
  {A : Finset D.X.S} {Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ} {M : D.X.S → ℝ≥0∞} {C : ℝ≥0∞}

lemma quarter_ne_zero : ((1 / 4 : ℝ) : ℂ) ≠ 0 := by norm_num

/-- **A change of the centre** at a point `x ∈ A` which is not special: after a change of the
structures `k_n` by diffeomorphisms which converge to the identity, the maps near `x` are the maps
`z ↦ u_n(z_n + z / 4)` for given points `z_n → 0`. -/
theorem recentre [DecidableEq D.X.S] (h : BubbleState om J ε U D V A Ψ M) {x : D.X.S} (hx : x ∈ A)
    (hxs : x ∉ D.X.special) {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 0))
    (hmass : LimMass (fun ρ n => energy om J (fun w => D.pull U n ((Ψ x).symm (z n + (1 / 4 : ℝ) * w)))
      (annulus (0 / ρ) ρ)) (M x)) :
    ∃ (N : ℕ) (f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) D.X.S D.X.S ∞)
      (k' : ℕ → AlmostComplexStructure E2 D.X.S)
      (hf : ∀ n, ∀ q ∈ D.𝒟.union, f n =ᶠ[𝓝 q] fun q => q)
      (hm : ∀ n i, f n (D.X.marked i) = D.X.marked i)
      (hh : ∀ n, IsHolDiffeo (f n) (k' n) (D.k (n + N))) (hk' : Tendsto k' atTop (𝓝 D.X.j)),
      BubbleState om J ε (fun n => U (n + N)) ((D.comp (strictMono_shift N)).adjust f k' hf hm hh hk')
        V A (update Ψ x (affChart (Ψ x) 0 quarter_ne_zero) :
          D.X.S → OpenPartialHomeomorph D.X.S ℂ) M ∧
      ∀ n w, ‖w‖ < 1 → ((D.comp (strictMono_shift N)).adjust f k' hf hm hh hk').pull
        (fun n => U (n + N)) n ((affChart (Ψ x) 0 quarter_ne_zero).symm w) =
          D.pull U (n + N) ((Ψ x).symm (z (n + N) + (1 / 4 : ℝ) * w)) := by
  have hd := h.disk x hx
  have hxn : x ∉ nodalPts D.X := fun hn => hxs (Or.inr hn)
  have hxm : ∀ i, D.X.marked i ≠ x := fun i hi => hxs (Or.inl ⟨i, hi⟩)
  obtain ⟨f, k', h1, h2, h3, h4, h5, h6⟩ := exists_move_point D.k_lim
    (⟨hd.hol.smooth, hd.hol.smooth_symm, hd.hol.holo⟩ : HolChart D.X.j (Ψ x)) one_pos hd.target
    (Eventually.of_forall fun n w hw => h.struct x hx n _ ⟨w, ball_subset_closedBall hw, rfl⟩) hz
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.and h6)
  have h7 : ∀ q ∈ D.𝒟.union, q ∉ (Ψ x).symm '' closedBall 0 1 := fun q hq hq' => by
    obtain ⟨y, hy⟩ := SmallDiskStructure.mem_union.1 hq
    exact disjoint_left.1 (hd.disjoint y fun hyx => hxn (hyx ▸ y.2)) hy hq'
  have hf : ∀ n, ∀ q ∈ D.𝒟.union, f (n + N) =ᶠ[𝓝 q] fun q => q := fun n q hq => h1 _ q (h7 q hq)
  have hm : ∀ n i, f (n + N) (D.X.marked i) = D.X.marked i := fun n i =>
    (h1 _ _ (hd.marked i (hxm i))).eq_of_nhds
  have hk' : Tendsto (fun n => k' (n + N)) atTop (𝓝 D.X.j) :=
    h5.comp (strictMono_shift N).tendsto_atTop
  set D' := (D.comp (strictMono_shift N)).adjust (fun n => f (n + N)) (fun n => k' (n + N)) hf hm
    (fun n => h4 (n + N)) hk' with hD'
  have hpull : ∀ n q, q ∈ D.𝒟.dom (D.c (n + N)) → D'.pull (fun n => U (n + N)) n q =
      D.pull U (n + N) (f (n + N) q) := fun n q hq =>
    (D.comp (strictMono_shift N)).pull_adjust hf hm (fun n => h4 (n + N)) hk' _ hq
  have hquart : ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 := by
    rw [Complex.norm_real]; norm_num
  obtain ⟨hd1, hd2⟩ := hd.aff hxn quarter_ne_zero (by rw [hquart]; norm_num)
  have hd3 : (affChart (Ψ x) 0 quarter_ne_zero).symm '' closedBall 0 1 ⊆ (Ψ x).symm '' closedBall 0 1 :=
    hd2.trans (image_mono (closedBall_subset_closedBall (by rw [hquart]; norm_num)))
  have hx0 : ∀ n, parAt x (D.c n) = 0 := fun n => dif_neg hxn
  have hform : ∀ n w, ‖w‖ < 1 → D'.pull (fun n => U (n + N)) n
      ((affChart (Ψ x) 0 quarter_ne_zero).symm w) =
        D.pull U (n + N) ((Ψ x).symm (z (n + N) + (1 / 4 : ℝ) * w)) := fun n w hw => by
    have h8 : (((1 / 4 : ℝ) : ℂ) * w) ∈ closedBall (0 : ℂ) (1 / 2) := by
      rw [mem_closedBall_zero_iff, norm_mul, hquart]; linarith
    have h9 : (affChart (Ψ x) 0 quarter_ne_zero).symm w ∈ D.𝒟.dom (D.c (n + N)) :=
      hd1.mem_dom hw (Or.inr (hx0 _))
    rw [hpull n _ h9, affChart_symm, zero_add, (hN _ (Nat.le_add_left N n)).1 _ h8]
  -- the maps near the other discs are unchanged
  have hsame : ∀ (p : D.X.S) (φ : OpenPartialHomeomorph D.X.S ℂ), AttachDisk D.𝒟 p φ →
      (∀ q ∈ φ.symm '' closedBall 0 1, q ∉ (Ψ x).symm '' closedBall 0 1) → ∀ μ : ℝ≥0∞,
      LimMass (D.neckEnergy om J U p φ) μ → LimMass (D'.neckEnergy om J (fun n => U (n + N)) p φ) μ := by
    intro p φ hφ hoff μ hμ
    refine (hμ.comp (strictMono_shift N).tendsto_atTop).congr_small (ρ₀ := 1)
      (fun n => D.monotone_neckEnergy U p φ (n + N)) (fun n => D'.monotone_neckEnergy _ p φ n) one_pos ?_
    refine fun ρ hρ hρ1 => Eventually.of_forall fun n => energy_congr (isOpen_annulus _ _) fun w hw => ?_
    have h8 : ‖w‖ < 1 := hw.2.trans_le hρ1
    have h9 : ‖parAt p (D.c (n + N))‖ < ‖w‖ :=
      (le_div_self (norm_nonneg _) hρ hρ1).trans_lt hw.1
    have h10 := hpull n (φ.symm w) (hφ.mem_dom h8 (Or.inl h9))
    rw [(h1 (n + N) _ (hoff _ (mem_unit_disc φ h8.le))).eq_of_nhds] at h10
    exact h10.symm
  set Ψ' : D.X.S → OpenPartialHomeomorph D.X.S ℂ := update Ψ x (affChart (Ψ x) 0 quarter_ne_zero) with hΨ'
  have e1 : Ψ' x = affChart (Ψ x) 0 quarter_ne_zero := update_self _ _ _
  have e2 : ∀ p, p ≠ x → Ψ' p = Ψ p := fun p hp => update_of_ne hp _ _
  refine ⟨N, fun n => f (n + N), fun n => k' (n + N), hf, hm, fun n => h4 (n + N), hk', ?_, hform⟩
  refine ⟨h.hol, fun p hp hn => ?_, fun p hp => ?_, ?_, fun p hp n q hq => ?_, fun p hp => ?_,
    fun y hy => ?_, h.stable⟩
  · -- convergence
    have h8 := SmoothConvAt.comp (f₂ := D.pull U) (g₂ := V) (g := fun q => q) (h.conv p hp hn) (h3 p)
    refine (h8.comp_index (strictMono_shift N).tendsto_atTop).congr ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [(D.comp (strictMono_shift N)).eventually_mem_dom hn] with q hq using hpull _ _ hq
  · by_cases hpx : p = x
    · rw [hpx, e1]; exact hd1
    · rw [e2 p hpx]; exact h.disk p hp
  · intro p hp p' hp' hne
    have hsub : ∀ q, (Ψ' q).symm '' closedBall 0 1 ⊆
        (Ψ q).symm '' closedBall 0 1 := fun q => by
      by_cases hq : q = x
      · rw [hq, e1]; exact hd3
      · rw [e2 q hq]
    exact (h.disj hp hp' hne).mono (hsub p) (hsub p')
  · by_cases hpx : p = x
    · rw [hpx, e1] at hq
      obtain ⟨w, hw, rfl⟩ := hd2 hq
      exact (hN _ (Nat.le_add_left N n)).2 w (by
        rw [hquart, mem_closedBall_zero_iff] at hw
        rw [mem_ball_zero_iff]; linarith)
    · rw [e2 p hpx] at hq
      have h8 := (h4 (n + N)).eq_of_id (h1 (n + N) q (disjoint_left.1 (h.disj hp hx hpx) hq))
      exact h8.trans (h.struct p hp _ q hq)
  · by_cases hpx : p = x
    · rw [hpx, e1]
      refine ⟨(h.mass x hx).1, ?_⟩
      refine (hmass.comp (strictMono_shift N).tendsto_atTop).congr_small (ρ₀ := 1)
        (fun n => monotone_neck _ le_rfl) (fun n => D'.monotone_neckEnergy _ x _ n) one_pos ?_
      refine fun ρ hρ hρ1 => Eventually.of_forall fun n => ?_
      change _ = energy om J _ (annulus (‖parAt x (D.c (n + N))‖ / ρ) ρ)
      rw [hx0, norm_zero]
      exact energy_congr (isOpen_annulus _ _) fun w hw => (hform n w (hw.2.trans_le hρ1)).symm
    · rw [e2 p hpx]
      exact ⟨(h.mass p hp).1, hsame p _ (h.disk p hp)
        (fun q hq => disjoint_left.1 (h.disj hp hx hpx) hq) _ (h.mass p hp).2⟩
  · have h8 : AttachDisk D.𝒟 y.1 (D.𝒟.chart y) := attachDisk_nodal y
    exact hsame y.1 _ h8 (fun q hq => h7 q (SmallDiskStructure.mem_union.2 ⟨y, by
      rw [h8.norm_image] at hq; exact hq⟩)) _ (h.neck y hy)

end BubbleState

end GWMemoir.General
