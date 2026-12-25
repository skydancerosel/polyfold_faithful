import SFT.Building.MovedGerm

/-!
# The constraints of `Ψ'` on the glued maps of `Ψ`, at moved points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13.

Let `Φ₀ : Ψ(p₀) → Ψ'(p₀')` be an isomorphism, `Ξ'` the constraint points of `Ψ'`, `x₀ = φ₀⁻¹(Ξ')`. For `(p, x)` near `(p₀, x₀)` there are isomorphisms `φ_{p,x} : S_{ã(p)} → S'_{μ(p,x)}` with
`φ_{p,x}(x_z) = z`. The points `x₀` may lie in the discs of `Ψ`, at necks which are glued at `p₀` or not.

* `BuildingFamily.MoveData`, **`exists_moveData`**: the isomorphism in the pieces, the points `x₀` and the germs `φ_{p,x}`.
* `MoveData.tau`, `MoveData.w`: the parameters `(ã(p), v, x)`; `MoveData.pt`: the points `x_z`.
* **`MoveData.fn`**: the function `E'(p, x)`: `E'(p, x)_z = pr ψ_z(u_{w_p}(x_z))` for the first kind, and `(a_{w_p}(x_z) - ave_{υ ∈ Υ'_i} a_{w_p}(φ_{p,x}⁻¹(υ)) - ā_z, pr ψ_z(u_{w_p}(x_z)))` for the
  second kind, where `u_{w_p}` is written in `ℝᴺ'` with `Θ`.
* **`MoveData.eventually_contDiffAt_fn`**: on level `m` it is of class `C^{m+1}` in `(p, x)`, for all `m`, near the points over one neighbourhood of `(p₀, x₀)` on level `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Parameters -/

section OneSide

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}

namespace BuildingFamily

variable (𝓕 : BuildingFamily B P F₀)

/-- The parameters `(ã(p), v)` are smooth functions on every level. -/
theorem contDiffAt_famPar (m : ℕ) {p : (𝓕.PSp N hB) m} (hp : ((𝓕.PSp N hB).toBase m p).1 ∈ glueOpen hB) (c : I) :
    ContDiffAt ℝ ∞ (fun p : (𝓕.PSp N hB) m => 𝓕.famPar ((𝓕.PSp N hB).toBase m p) c) p := by
  obtain ⟨V, U, D, h⟩ := 𝓕.exists_psp_parts N hB m
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun e => ?_) ?_
  · have e1 : (fun p : (𝓕.PSp N hB) m => glPar ((𝓕.PSp N hB).toBase m p).1 (Sym2.map (Sigma.mk c) e.1)) =
        fun p => glPar ((GSp δ hB N).toBase m (U p)) (Sym2.map (Sigma.mk c) e.1) := funext fun p => by rw [(h p).2.1]
    rw [e1]
    have h2 := contDiffAt_glPar hB m (x := U p) (by rw [← (h p).2.1]; exact hp) (Sym2.map (Sigma.mk c) e.1)
    exact h2.comp p (f := fun p : (𝓕.PSp N hB) m => U p) U.contDiff.contDiffAt
  · have e1 : (fun p : (𝓕.PSp N hB) m => ((𝓕.PSp N hB).toBase m p).2 c) = fun p => D p c := funext fun p => by rw [(h p).2.2]
    rw [e1]
    exact (contDiff_pi.1 D.contDiff c).contDiffAt

theorem continuousAt_famPar {p : (𝓕.PSp N hB) 0} (hp : p.1 ∈ glueOpen hB) (c : I) : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => 𝓕.famPar p c) p :=
  (𝓕.contDiffAt_famPar 0 (p := p) hp c).continuousAt

theorem eventually_famPar_mem_of_mem {p : (𝓕.PSp N hB) 0} (hp : p.1 ∈ glueOpen hB) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) :
    ∀ᶠ p in 𝓝 p, ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O :=
  eventually_all.2 fun c => (𝓕.continuousAt_famPar hp c).eventually ((𝓕.T.F c).isOpen_O.mem_nhds (hO c))

end BuildingFamily

end OneSide

/-! ## 2. The data -/

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

/-- The points of the pieces with the index `e c`. -/
theorem exists_pre (e : I ≃ I') (z : (NodedSurface.sigma Y').S) : ∃ (c : I) (q : (Y' (e c)).S), (⟨e c, q⟩ : (NodedSurface.sigma Y').S) = z := by
  obtain ⟨c', q⟩ := z
  obtain ⟨c, rfl⟩ := e.surjective c'
  exact ⟨c, q, rfl⟩

/-- The piece `c` with `z ∈ Y' (e c)`. -/
def preC (e : I ≃ I') (z : (NodedSurface.sigma Y').S) : I := (exists_pre e z).choose

/-- The point `z` as a point of the piece `e c`. -/
def preQ (e : I ≃ I') (z : (NodedSurface.sigma Y').S) : (Y' (e (preC e z))).S := (exists_pre e z).choose_spec.choose

theorem pre_eq (e : I ≃ I') (z : (NodedSurface.sigma Y').S) : (⟨e (preC e z), preQ e z⟩ : (NodedSurface.sigma Y').S) = z := (exists_pre e z).choose_spec.choose_spec

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

/-- **The data of a transition**: the isomorphism `Φ₀` on the pieces, points `y_i ∈ S` over the points `φ₀⁻¹(i)`, for all marked points `i` of `Ψ'`, and the germs `φ_{p,x}` on the pieces. -/
structure MoveData (S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀') where
  /-- the bijection of the pieces -/
  e : I ≃ I'
  /-- `φ₀` on the pieces -/
  χ : ∀ c, ((𝓕.T.F c).surf .exponential (𝓕.parO p₀ c)).X.Iso ((𝓕'.T.F (e c)).surf .exponential (𝓕'.parO p₀' (e c))).X
  eq : ∀ c ζ, S.ψ.φ ⟨c, ζ⟩ = ⟨e c, (χ c).φ ζ⟩
  /-- the points over `φ₀⁻¹(i)` -/
  y : ∀ c, (markedPieces B' P' (e c)).marks → (markedPieces B P c).X.S
  start : ∀ c, IsStartPt (χ c) (y c)
  /-- the points over the punctures and marked points of the building are those of `Ψ` -/
  label : ∀ c i l, l ≠ PointLabel.extra → i.1 ∈ (markedPieces B' P' (e c)).P l → y c i ∈ (markedPieces B P c).P l
  /-- the germs -/
  g : ∀ c, PtGerm (χ c) (y c)

/-- **The data exist.** -/
theorem exists_moveData (S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀') : Nonempty (MoveData S) := by
  obtain ⟨e, χ, h1⟩ := NodedSurface.Iso.exists_pieces (Y := fun c => (𝓕.T.member (𝓕.parO p₀) c).X) (Y' := fun c => (𝓕'.T.member (𝓕'.parO p₀') c).X) S.ψ
  have hy : ∀ c, ∀ i : (markedPieces B' P' (e c)).marks, ∃ y : (markedPieces B P c).X.S, y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c) ∧ y ∉ nodalPts (markedPieces B P c).X ∧
      (χ c).φ ((𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p₀) c) y) = (𝓕'.S.G (e c)).𝒟.proj (𝓕'.T.plumb (𝓕'.parO p₀') (e c)) i.1 ∧
      ∀ l, l ≠ PointLabel.extra → i.1 ∈ (markedPieces B' P' (e c)).P l → y ∈ (markedPieces B P c).P l := fun c i => by
    have ha' := (𝓕'.T.isUniformizing (e c)).adm
    have ha := (𝓕.T.isUniformizing c).adm
    by_cases hl : ∃ l, l ≠ PointLabel.extra ∧ i.1 ∈ (markedPieces B' P' (e c)).P l
    · obtain ⟨l, hl, hi⟩ := hl
      have h2 : (⟨e c, (𝓕'.S.G (e c)).𝒟.proj (𝓕'.T.plumb (𝓕'.parO p₀') (e c)) i.1⟩ : (multi (𝓕'.T.member (𝓕'.parO p₀'))).S) ∈ multiMarks (𝓕'.T.member (𝓕'.parO p₀')) l := mem_image_of_mem _ hi
      rw [← S.marks l hl] at h2
      obtain ⟨⟨c₁, ζ⟩, h3, h4⟩ := h2
      have h5 := (h1 c₁ ζ).symm.trans h4
      obtain rfl : c₁ = c := e.injective (congrArg Sigma.fst h5)
      have h6 := sigma_mk_injective (β := fun c => (𝓕'.T.member (𝓕'.parO p₀') c).X.S) h5
      obtain ⟨y, h7, h7'⟩ := h3
      have h8 : y ∈ (markedPieces B P c₁).marks := mem_iUnion_of_mem l h7
      refine ⟨y, 𝓕.T.marks_dom _ _ h8, disjoint_left.1 ha.off_nodes h8, (congrArg (χ c₁).φ h7').trans h6, fun l' _ hi' => ?_⟩
      by_cases hll : l' = l
      · rw [hll]; exact h7
      · exact absurd hi (disjoint_left.1 (ha'.disjoint l' l hll) hi')
    · obtain ⟨y, h2, h3, h4⟩ := exists_lift_of_iso (F' := 𝓕'.T.F (e c)) (χ c) (disjoint_left.1 ha'.off_nodes i.2) (𝓕'.T.marks_dom (𝓕'.parO p₀') (e c) i.2)
      exact ⟨y, h2, h3, h4, fun l h5 h6 => absurd ⟨l, h5, h6⟩ hl⟩
  choose y h2 h3 h4 h5 using hy
  have hs : ∀ c, IsStartPt (F := 𝓕.T.F c) (F' := 𝓕'.T.F (e c)) (χ c) (y c) := fun c => ⟨h2 c, h3 c, h4 c⟩
  exact ⟨⟨e, χ, h1, y, hs, h5, fun c => (exists_ptGerm (𝓕'.T.isUniformizing (e c)) (hs c)).some⟩⟩

namespace MoveData

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} (D : MoveData S) {A' : Anchors B'} {ℛ' : RN N' → RN N'} (K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ') (hP : ↑K'.pts ⊆ P')

/-- The parameters `(ã, v, ξ)` on the piece `c`. -/
abbrev WSp (c : I) : Type := (𝓕.T.F c).Param × ((markedPieces B' P' (D.e c)).marks → E2)

open Classical in
/-- The coordinates of the marked points: `ξ_z` at the points `z ∈ Ξ'`; the other points do not move. -/
def xiOf (ξ : K'.pts → E2) (c : I) (i : (markedPieces B' P' (D.e c)).marks) : E2 :=
  if h : (⟨D.e c, i.1⟩ : (NodedSurface.sigma Y').S) ∈ K'.pts then ξ ⟨_, h⟩ else ptZero (D.y c) i

/-- **The parameter `(ã(p), v, ξ)`** on the piece `c`. -/
def w (q : (𝓕.PSp N hB) 0 × (K'.pts → E2)) (c : I) : D.WSp c := (𝓕.famPar q.1 c, D.xiOf K' q.2 c)

/-- The surface `S_{ã(p)}` with the marked points `x`. -/
def tau (q : (𝓕.PSp N hB) 0 × (K'.pts → E2)) (c : I) : DomainPar (𝓕.T.F c).𝒟 (markedPieces B' P' (D.e c)).marks := ptTau (𝓕.T.F c) (D.y c) (D.w K' q c)

include hP in
theorem mem_marks (z : K'.pts) : preQ D.e z.1 ∈ (markedPieces B' P' (D.e (preC D.e z.1))).marks :=
  mem_marks_markedPieces.2 (Or.inr ((pre_eq D.e z.1).symm ▸ hP z.2))

theorem plumb_eq (q : (𝓕.PSp N hB) 0 × (K'.pts → E2)) (c : I) : 𝓕.T.plumb (𝓕.parO q.1) c = GluingProfile.exponential.par (D.tau K' q c).1 := rfl

/-- The point `z ∈ Ξ'` as a marked point of a piece. -/
def idx (z : K'.pts) : (markedPieces B' P' (D.e (preC D.e z.1))).marks := ⟨_, D.mem_marks K' hP z⟩

/-- The point `y_z` over `φ₀⁻¹(z)`. -/
def yz (z : K'.pts) : (Y (preC D.e z.1)).S := D.y _ (D.idx K' hP z)

/-- **The coordinates of `x₀ = φ₀⁻¹(Ξ')`.** -/
def xi0 (z : K'.pts) : E2 := chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z) (D.yz K' hP z)

/-- **The points `x_z`.** -/
def pt (ξ : K'.pts → E2) (z : K'.pts) : (Y (preC D.e z.1)).S := (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).symm (ξ z)

theorem xiOf_idx (ξ : K'.pts → E2) (z : K'.pts) : D.xiOf K' ξ _ (D.idx K' hP z) = ξ z := by
  have h : (⟨D.e (preC D.e z.1), preQ D.e z.1⟩ : (NodedSurface.sigma Y').S) = z.1 := pre_eq D.e z.1
  have h1 : (⟨D.e (preC D.e z.1), (D.idx K' hP z).1⟩ : (NodedSurface.sigma Y').S) ∈ K'.pts := by
    change (⟨D.e (preC D.e z.1), preQ D.e z.1⟩ : (NodedSurface.sigma Y').S) ∈ K'.pts
    rw [h]; exact z.2
  exact (dif_pos h1).trans (congrArg ξ (Subtype.ext h))

/-- The marked point of `tau` with the index `z` is `x_z`. -/
theorem ptOf_idx (ξ : K'.pts → E2) (z : K'.pts) : ptOf (D.y _) (D.xiOf K' ξ _) (D.idx K' hP z) = D.pt K' hP ξ z :=
  congrArg (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).symm (D.xiOf_idx K' hP ξ z)

/-- The index of a marked point in the piece `c`. -/
theorem idx_congr {T : Type*} (f : ∀ c, (markedPieces B' P' (D.e c)).marks → T) (z : K'.pts) {c : I} {i : (markedPieces B' P' (D.e c)).marks}
    (h : (⟨D.e c, i.1⟩ : (NodedSurface.sigma Y').S) = z.1) : f _ (D.idx K' hP z) = f c i := by
  have key : ∀ (c₁ : I) (i₁ : (markedPieces B' P' (D.e c₁)).marks), (⟨D.e c₁, i₁.1⟩ : (NodedSurface.sigma Y').S) = ⟨D.e c, i.1⟩ → f c₁ i₁ = f c i := fun c₁ i₁ h1 => by
    obtain rfl : c₁ = c := D.e.injective (congrArg Sigma.fst h1)
    exact congrArg (f c₁) (Subtype.ext (sigma_mk_injective (β := fun c => (Y' c).S) h1))
  exact key _ _ ((pre_eq D.e z.1).trans h.symm)

theorem xiOf_xi0 (c : I) : D.xiOf K' (D.xi0 K' hP) c = ptZero (D.y c) := funext fun i => by
  unfold xiOf
  split_ifs with h
  · exact D.idx_congr K' hP (fun c i => ptZero (D.y c) i) ⟨_, h⟩ rfl
  · rfl

theorem pt_xi0 (z : K'.pts) : D.pt K' hP (D.xi0 K' hP) z = D.yz K' hP z := (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).left_inv (mem_chart_source E2 _)

theorem w_base (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (c : I) : D.w K' (p₀, D.xi0 K' hP) c = ((𝓕.parO p₀ c).1, ptZero (D.y c)) :=
  Prod.ext (optO_val _ (hO c)).symm (D.xiOf_xi0 K' hP c)

theorem tau_base (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (c : I) : D.tau K' (p₀, D.xi0 K' hP) c = ptPar (𝓕.T.F c) (𝓕.parO p₀ c) (D.y c) := by
  rw [tau, D.w_base K' hP hO]; exact ptTau_zero _ _ _

variable [∀ c, Fintype (markedPieces B' P' c).marks]

/-- The parameters `(ã(p), v, ξ)` are smooth functions of `(p, ξ)` on every level. -/
theorem contDiffAt_w (m : ℕ) {q : (𝓕.PSp N hB) m × (K'.pts → E2)} (hq : ((𝓕.PSp N hB).toBase m q.1).1 ∈ glueOpen hB) (c : I) :
    ContDiffAt ℝ ∞ (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => D.w K' ((𝓕.PSp N hB).toBase m q.1, q.2) c) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => 𝓕.famPar ((𝓕.PSp N hB).toBase m q.1) c) q :=
    (𝓕.contDiffAt_famPar m hq c).comp q (f := fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => q.1) contDiffAt_fst
  refine h1.prodMk (contDiffAt_pi.2 fun i => ?_)
  change ContDiffAt ℝ ∞ (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => D.xiOf K' q.2 c i) q
  unfold xiOf
  split_ifs with hi
  · exact (contDiff_pi.1 contDiff_snd _).contDiffAt
  · exact contDiffAt_const

theorem tendsto_w (hp : p₀.1 ∈ glueOpen hB) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (c : I) :
    Tendsto (fun q => D.w K' q c) (𝓝 (p₀, D.xi0 K' hP)) (𝓝 ((𝓕.parO p₀ c).1, ptZero (D.y c))) := by
  rw [← D.w_base K' hP hO]
  exact (D.contDiffAt_w K' 0 (q := (p₀, D.xi0 K' hP)) hp c).continuousAt

/-! ## 3. The function -/

/-- The average over the anchors of `Ψ'` on the floor `i`, transported by `φ_{p,x}`. -/
def mean (A' : Anchors B') {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} (q : (𝓕.PSp N hB) 0 × (K'.pts → E2)) (i : Fin (B'.top + 1)) : ℝ :=
  ((A'.Υ i).card : ℝ)⁻¹ * ∑ υ ∈ A'.Υ i, (𝓕.gval L β q.1 (preC D.e υ) ((D.g _).inv (D.tau K' q _)
    ((𝓕'.S.G _).𝒟.proj ((𝓕'.T.F _).c .exponential ((D.g _).μ (D.tau K' q _))) (preQ D.e υ)))).1

/-- **The function `E'(p, x)`**: the equations of the constraints of `Ψ'` for the map `w_p` and the points `x_z`. The averages are over the points `φ_{p,x}⁻¹(υ)`, `υ ∈ Υ'`. -/
def fn (q : (𝓕.PSp N hB) 0 × (K'.pts → E2)) (z : K'.pts) : (K'.type z.1).tgt :=
  let v := 𝓕.gval L β q.1 (preC D.e z.1) ((𝓕.S.G _).𝒟.proj _ (D.pt K' hP q.2 z))
  (K'.type z.1).eqn (v.1, Θ v.2) (D.mean A' q (flo hB' z.1))

/-! ## 4. Regularity -/

/-- Lifts of the points `φ_{p,x}⁻¹(υ)`. -/
structure IsLift (Φ : ∀ υ : (NodedSurface.sigma Y').S, D.WSp (preC D.e υ) → (Y (preC D.e υ)).S) : Prop where
  smooth : ∀ i, ∀ υ ∈ A'.Υ i, ∀ᶠ w in 𝓝 ((𝓕.parO p₀ (preC D.e υ)).1, ptZero (D.y (preC D.e υ))), ContMDiffAt 𝓘(ℝ, D.WSp (preC D.e υ)) 𝓘(ℝ, E2) ∞ (Φ υ) w
  off : ∀ i, ∀ υ ∈ A'.Υ i, Φ υ ((𝓕.parO p₀ (preC D.e υ)).1, ptZero (D.y (preC D.e υ))) ∉ nodalPts (Y (preC D.e υ))
  target : ∀ i, ∀ υ ∈ A'.Υ i, preQ D.e υ ∉ (𝓕'.S.G (D.e (preC D.e υ))).𝒟.union
  val : ∀ i, ∀ υ ∈ A'.Υ i, ∀ᶠ w in 𝓝 ((𝓕.parO p₀ (preC D.e υ)).1, ptZero (D.y (preC D.e υ))),
    Φ υ w ∈ (𝓕.S.G _).𝒟.dom (GluingProfile.exponential.par (ptTau (𝓕.T.F _) (D.y _) w).1) ∧
      (𝓕.S.G _).𝒟.proj (GluingProfile.exponential.par (ptTau (𝓕.T.F _) (D.y _) w).1) (Φ υ w) = (D.g _).inv (ptTau (𝓕.T.F _) (D.y _) w)
        ((𝓕'.S.G _).𝒟.proj ((𝓕'.T.F _).c .exponential ((D.g _).μ (ptTau (𝓕.T.F _) (D.y _) w))) (preQ D.e υ))

theorem exists_isLift (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) : ∃ Φ, D.IsLift (A' := A') Φ := by
  have hu : ∀ υ : (NodedSurface.sigma Y').S, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union → preQ D.e υ ∉ (𝓕'.S.G (D.e (preC D.e υ))).𝒟.union := fun υ h => by
    have h1 : ∀ ζ : (NodedSurface.sigma Y').S, ζ = υ → ζ.2 ∉ (𝓕'.S.G ζ.1).𝒟.union := by rintro _ rfl; exact h
    exact h1 _ (pre_eq D.e υ)
  have h : ∀ υ : (NodedSurface.sigma Y').S, ∃ Φ : D.WSp (preC D.e υ) → (Y (preC D.e υ)).S, ∀ i, υ ∈ A'.Υ i → _ ∧ _ ∧ _ := fun υ => by
    by_cases hυ : ∃ i, υ ∈ A'.Υ i
    · obtain ⟨i, hi⟩ := hυ
      obtain ⟨Φ, h1⟩ := (D.g (preC D.e υ)).exists_inv_lift (hu υ (hA i υ hi))
      exact ⟨Φ, fun _ _ => h1⟩
    · exact ⟨fun _ => (nonempty_piece _).some, fun i hi => absurd ⟨i, hi⟩ hυ⟩
  choose Φ hΦ using h
  exact ⟨Φ, fun i υ h => (hΦ υ i h).1, fun i υ h => (hΦ υ i h).2.1, fun i υ h => hu υ (hA i υ h), fun i υ h => (hΦ υ i h).2.2⟩

variable (Φ : ∀ υ : (NodedSurface.sigma Y').S, D.WSp (preC D.e υ) → (Y (preC D.e υ)).S)

/-- **The points where the local formula holds.** -/
structure IsReg (q : (𝓕.PSp N hB) 0 × (K'.pts → E2)) : Prop where
  glue : GlueReg q.1.1
  param : ∀ c, 𝓕.famPar q.1 c ∈ (𝓕.T.F c).O
  chart : ∀ z, q.2 z ∈ (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).target
  dom : ∀ z, D.pt K' hP q.2 z ∈ (𝓕.S.G _).𝒟.dom (𝓕.T.plumb (𝓕.parO q.1) _)
  off : ∀ z, (⟨_, D.pt K' hP q.2 z⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts
  floor : ∀ z, B.floor ⟨_, D.pt K' hP q.2 z⟩ = B.floor ⟨_, D.yz K' hP z⟩
  src : ∀ z, Θ (repVal 𝓕.𝔅 L β q.1.1 ⟨_, D.pt K' hP q.2 z⟩).2 ∈ (K'.type z.1).C.ψ.source
  lift : ∀ i, ∀ υ ∈ A'.Υ i, ContMDiffAt 𝓘(ℝ, D.WSp (preC D.e υ)) 𝓘(ℝ, E2) ∞ (Φ υ) (D.w K' q _)
  lift_dom : ∀ i, ∀ υ ∈ A'.Υ i, Φ υ (D.w K' q _) ∈ (𝓕.S.G _).𝒟.dom (𝓕.T.plumb (𝓕.parO q.1) _)
  lift_val : ∀ i, ∀ υ ∈ A'.Υ i, (𝓕.S.G _).𝒟.proj (𝓕.T.plumb (𝓕.parO q.1) _) (Φ υ (D.w K' q _)) = (D.g _).inv (D.tau K' q _)
    ((𝓕'.S.G _).𝒟.proj ((𝓕'.T.F _).c .exponential ((D.g _).μ (D.tau K' q _))) (preQ D.e υ))
  lift_off : ∀ i, ∀ υ ∈ A'.Υ i, (⟨_, Φ υ (D.w K' q _)⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts
  lift_floor : ∀ z : K'.pts, ∀ υ ∈ A'.Υ (flo hB' z.1), floorIndex q.1.1.1 (B.floor ⟨_, D.yz K' hP z⟩) = floorIndex q.1.1.1 (B.floor ⟨_, Φ υ (D.w K' q _)⟩)

variable {K' Φ}

/-- The floor of `y_z`. -/
def fz (z : K'.pts) : Fin (B.top + 1) := flo hB ⟨_, D.yz K' hP z⟩

variable (K' Φ) in
/-- The local formula for `E'`. -/
def loc (q : (𝓕.PSp N hB) 0 × (K'.pts → E2)) (z : K'.pts) : (K'.type z.1).tgt :=
  (K'.type z.1).eqn ((tShift (-gluedShift q.1.1.1 (D.fz hP z)) (repVal 𝓕.𝔅 L β q.1.1 ⟨_, D.pt K' hP q.2 z⟩)).1,
      Θ (tShift (-gluedShift q.1.1.1 (D.fz hP z)) (repVal 𝓕.𝔅 L β q.1.1 ⟨_, D.pt K' hP q.2 z⟩)).2)
    (((A'.Υ (flo hB' z.1)).card : ℝ)⁻¹ * ∑ υ ∈ A'.Υ (flo hB' z.1), (tShift (-gluedShift q.1.1.1 (D.fz hP z)) (repVal 𝓕.𝔅 L β q.1.1 ⟨_, Φ υ (D.w K' q _)⟩)).1)

theorem IsReg.fn_eq (hβ : IsCutoff β) {q : (𝓕.PSp N hB) 0 × (K'.pts → E2)} (hq : D.IsReg K' hP Φ q) : D.fn K' hP q = D.loc K' hP Φ q := funext fun z => by
  have h1 : 𝓕.gval L β q.1 (preC D.e z.1) ((𝓕.S.G _).𝒟.proj _ (D.pt K' hP q.2 z)) = repVal 𝓕.𝔅 L β q.1.1 ⟨_, D.pt K' hP q.2 z⟩ := gval_proj hβ hq.glue hq.param (hq.dom z)
  have h2 : D.mean A' q (flo hB' z.1) = ((A'.Υ (flo hB' z.1)).card : ℝ)⁻¹ * ∑ υ ∈ A'.Υ (flo hB' z.1), (repVal 𝓕.𝔅 L β q.1.1 ⟨_, Φ υ (D.w K' q _)⟩).1 := by
    unfold mean
    refine congrArg _ (Finset.sum_congr rfl fun υ hυ => congrArg Prod.fst ?_)
    exact (congrArg (𝓕.gval L β q.1 _) (hq.lift_val _ υ hυ).symm).trans (gval_proj hβ hq.glue hq.param (hq.lift_dom _ υ hυ))
  have hc : ((A'.Υ (flo hB' z.1)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (A'.nonempty _))
  have h3 : D.fn K' hP q z = (K'.type z.1).eqn ((repVal 𝓕.𝔅 L β q.1.1 ⟨_, D.pt K' hP q.2 z⟩).1, Θ (repVal 𝓕.𝔅 L β q.1.1 ⟨_, D.pt K' hP q.2 z⟩).2)
      (((A'.Υ (flo hB' z.1)).card : ℝ)⁻¹ * ∑ υ ∈ A'.Υ (flo hB' z.1), (repVal 𝓕.𝔅 L β q.1.1 ⟨_, Φ υ (D.w K' q _)⟩).1) := by rw [← h1, ← h2]; rfl
  rw [h3, loc]
  simp only [tShift]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc]
  exact ((K'.type z.1).eqn_shift (_, _) _ _).symm

/-- **The local formula is of class `C^{m+1}` on level `m`.** -/
theorem IsReg.contDiffAt_loc (hβ : IsCutoff β) (hΘ : ContDiff ℝ ∞ Θ) (m : ℕ) {q : (𝓕.PSp N hB) m × (K'.pts → E2)} (hq : D.IsReg K' hP Φ ((𝓕.PSp N hB).toBase m q.1, q.2)) :
    ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => D.loc K' hP Φ ((𝓕.PSp N hB).toBase m q.1, q.2)) q := contDiffAt_pi.2 fun z => by
  have hle : ((m : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨V, U, D₁, h⟩ := 𝓕.exists_psp_parts N hB m
  have hU : ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => U q.1) q := (U.contDiff.comp contDiff_fst).contDiffAt
  have hmk : ∀ (c : I) {f : (𝓕.PSp N hB) m × (K'.pts → E2) → (Y c).S}, ContMDiffAt 𝓘(ℝ, (𝓕.PSp N hB) m × (K'.pts → E2)) 𝓘(ℝ, E2) ∞ f q →
      ContMDiffAt 𝓘(ℝ, (𝓕.PSp N hB) m × (K'.pts → E2)) 𝓘(ℝ, E2) (m + 1) (fun q => (⟨c, f q⟩ : (NodedSurface.sigma Y).S)) q := fun c f hf =>
    (ContMDiffAt.comp (g := fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) q (contMDiff_sigmaMk' (k := ∞) c).contMDiffAt hf).of_le hle
  -- a value of the glued map
  have key : ∀ (c : I) {f : (𝓕.PSp N hB) m × (K'.pts → E2) → (Y c).S}, ContMDiffAt 𝓘(ℝ, (𝓕.PSp N hB) m × (K'.pts → E2)) 𝓘(ℝ, E2) ∞ f q →
      f q ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO ((𝓕.PSp N hB).toBase m q.1)) c) → (⟨c, f q⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts →
      floorIndex ((𝓕.PSp N hB).toBase m q.1).1.1 (D.fz hP z) = floorIndex ((𝓕.PSp N hB).toBase m q.1).1.1 (B.floor ⟨c, f q⟩) →
      ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => tShift (-gluedShift ((𝓕.PSp N hB).toBase m q.1).1.1 (D.fz hP z)) (repVal 𝓕.𝔅 L β ((𝓕.PSp N hB).toBase m q.1).1 ⟨c, f q⟩)) q := by
    intro c f hf h1 h2 h3
    have e1 : (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => tShift (-gluedShift ((𝓕.PSp N hB).toBase m q.1).1.1 (D.fz hP z)) (repVal 𝓕.𝔅 L β ((𝓕.PSp N hB).toBase m q.1).1 ⟨c, f q⟩)) =
        fun q => tShift (-gluedShift ((GSp δ hB N).toBase m (U q.1)).1 (D.fz hP z)) (repVal 𝓕.𝔅 L β ((GSp δ hB N).toBase m (U q.1)) ⟨c, f q⟩) := funext fun q => by rw [(h q.1).2.1]
    rw [e1]
    have h4 := (mem_dom_iff_member hq.glue hq.param (c := c)).2 h1
    rw [(h q.1).2.1] at h3
    have h5 := hq.glue
    change GlueReg ((𝓕.PSp N hB).toBase m q.1).1 at h5
    change f q ∈ (𝓕.𝔅.𝒟 c).dom (gluePar ((𝓕.PSp N hB).toBase m q.1).1 c) at h4
    rw [(h q.1).2.1] at h4 h5
    exact contDiffAt_repVal hβ m hU (hmk c hf) h5 h4 h2 h3
  have p1 : ContMDiffAt 𝓘(ℝ, (𝓕.PSp N hB) m × (K'.pts → E2)) 𝓘(ℝ, E2) ∞ (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => D.pt K' hP q.2 z) q := by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).symm (q.2 z) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞)).contMDiffAt ((chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).open_target.mem_nhds (hq.chart z))
    exact ContMDiffAt.comp q (f := fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => q.2 z) h1 (contDiff_pi.1 contDiff_snd z).contDiffAt.contMDiffAt
  have a1 := key _ p1 (hq.dom z) (hq.off z) (congrArg (floorIndex _) (hq.floor z).symm)
  have a2 : ∀ υ ∈ A'.Υ (flo hB' z.1), ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) =>
      (tShift (-gluedShift ((𝓕.PSp N hB).toBase m q.1).1.1 (D.fz hP z)) (repVal 𝓕.𝔅 L β ((𝓕.PSp N hB).toBase m q.1).1 ⟨_, Φ υ (D.w K' ((𝓕.PSp N hB).toBase m q.1, q.2) _)⟩)).1) q := fun υ hυ => by
    have h1 := ContMDiffAt.comp q (f := fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => D.w K' ((𝓕.PSp N hB).toBase m q.1, q.2) (preC D.e υ)) (hq.lift _ υ hυ)
      (D.contDiffAt_w K' m hq.glue.mem _).contMDiffAt
    exact (key _ h1 (hq.lift_dom _ υ hυ) (hq.lift_off _ υ hυ) (hq.lift_floor z υ hυ)).fst
  have a3 := (contDiffAt_const (𝕜 := ℝ) (n := (m + 1 : WithTop ℕ∞)) (c := ((A'.Υ (flo hB' z.1)).card : ℝ)⁻¹) (x := q)).mul (ContDiffAt.sum a2)
  have a4 := a1.fst.prodMk ((hΘ.contDiffAt.of_le hle).comp q a1.snd)
  exact (K'.type z.1).contDiffAt_eqn_comp hle a4 a3 (hq.src z)

/-! ## 5. Neighbourhood of `(p₀, x₀)` -/

/-- `Φ₀` maps the point over `x_z` to `z`. -/
theorem ψ_yz (z : K'.pts) : S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) _ (D.yz K' hP z)) = 𝓕'.T.pr (𝓕'.parO p₀') _ (preQ D.e z.1) :=
  (D.eq _ _).trans (congrArg (Sigma.mk (D.e (preC D.e z.1))) ((D.start _).apply (D.idx K' hP z)))

/-- `Φ₀` maps the point `Φ_υ` at `(p₀, x₀)` to `υ`. -/
theorem IsLift.base (hΦ : D.IsLift (A' := A') Φ) {i : Fin (B'.top + 1)} {υ : (NodedSurface.sigma Y').S} (hυ : υ ∈ A'.Υ i) :
    Φ υ ((𝓕.parO p₀ (preC D.e υ)).1, ptZero (D.y _)) ∈ (𝓕.S.G _).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) _) ∧
      preQ D.e υ ∈ (𝓕'.S.G _).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') _) ∧
      S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) _ (Φ υ ((𝓕.parO p₀ (preC D.e υ)).1, ptZero (D.y _)))) = 𝓕'.T.pr (𝓕'.parO p₀') _ (preQ D.e υ) := by
  have h1 := (hΦ.val i υ hυ).self_of_nhds
  generalize Φ υ ((𝓕.parO p₀ (preC D.e υ)).1, ptZero (D.y _)) = p at h1
  have h2 : ∀ t, t = ptPar (𝓕.T.F (preC D.e υ)) (𝓕.parO p₀ (preC D.e υ)) (D.y _) → (p ∈ (𝓕.S.G _).𝒟.dom (GluingProfile.exponential.par t.1) ∧
      (𝓕.S.G _).𝒟.proj (GluingProfile.exponential.par t.1) p = (D.g _).inv t ((𝓕'.S.G _).𝒟.proj ((𝓕'.T.F _).c .exponential ((D.g _).μ t)) (preQ D.e υ))) → preQ D.e υ ∈ (𝓕'.S.G _).𝒟.dom ((𝓕'.T.F _).c .exponential ((D.g _).μ t)) →
      p ∈ (𝓕.S.G _).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) _) ∧ preQ D.e υ ∈ (𝓕'.S.G _).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') _) ∧
      (D.χ _).φ ((𝓕.S.G _).𝒟.proj (𝓕.T.plumb (𝓕.parO p₀) _) p) = (𝓕'.S.G _).𝒟.proj (𝓕'.T.plumb (𝓕'.parO p₀') _) (preQ D.e υ) := by
    rintro _ rfl ⟨a1, a2⟩ a3
    have a4 := (congrArg ((D.g _).φ _) a2).trans (((D.g _).inv_apply (D.g _).smooth.self_of_nhds).2 _)
    obtain ⟨b1, b2⟩ := (D.g _).start_φ' a3 a4
    exact ⟨a1, b1, b2⟩
  obtain ⟨b1, b2, b3⟩ := h2 _ (ptTau_zero _ _ _) h1 (mem_dom_of_not_mem fun x hx => hΦ.target i υ hυ (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩))
  exact ⟨b1, b2, (D.eq _ _).trans (congrArg (Sigma.mk (D.e (preC D.e υ))) b3)⟩

theorem tendsto_pt (z : K'.pts) : Tendsto (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => D.pt K' hP q.2 z) (𝓝 (p₀, D.xi0 K' hP)) (𝓝 (D.yz K' hP z)) := by
  have h1 : ContinuousAt (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).symm (D.xi0 K' hP z) := (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).continuousAt_symm (mem_chart_target E2 _)
  have h2 : Tendsto (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => q.2 z) (𝓝 (p₀, D.xi0 K' hP)) (𝓝 (D.xi0 K' hP z)) := ((continuous_apply z).comp continuous_snd).continuousAt
  have h3 := h1.tendsto.comp h2
  rwa [show (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).symm (D.xi0 K' hP z) = D.yz K' hP z from D.pt_xi0 K' hP z] at h3

theorem eventually_pt_mem_dom (hp : p₀.1 ∈ glueOpen hB) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (z : K'.pts) :
    ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), D.pt K' hP q.2 z ∈ (𝓕.S.G _).𝒟.dom (𝓕.T.plumb (𝓕.parO q.1) _) := by
  have h0 := (PtGerm.tendsto_par (F := 𝓕.T.F (preC D.e z.1)) (D.y _) (𝓕.parO p₀ _)).comp (D.tendsto_w K' hP hp hO _)
  have h1 : Tendsto (fun q => 𝓕.T.plumb (𝓕.parO q.1) (preC D.e z.1)) (𝓝 (p₀, D.xi0 K' hP)) (𝓝 (𝓕.T.plumb (𝓕.parO p₀) (preC D.e z.1))) :=
    h0.congr fun q => (D.plumb_eq K' q _).symm
  exact ((h1.prodMk_nhds (D.tendsto_pt hP z)).eventually (isOpen_dom_family.mem_nhds ⟨(D.start _).mem_dom _, (D.start _).not_nodal _⟩)).mono fun q h => h.1

theorem eventually_src (hβ : IsCutoff β) (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (z : K'.pts)
    (hy0 : (⟨_, D.yz K' hP z⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (hs : Θ (repVal 𝓕.𝔅 L β p₀.1 ⟨_, D.yz K' hP z⟩).2 ∈ (K'.type z.1).C.ψ.source) :
    ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), Θ (repVal 𝓕.𝔅 L β q.1.1 ⟨_, D.pt K' hP q.2 z⟩).2 ∈ (K'.type z.1).C.ψ.source := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).symm (D.xi0 K' hP z) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞)).contMDiffAt ((chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).open_target.mem_nhds (mem_chart_target E2 _))
  have h2 : ContMDiffAt 𝓘(ℝ, (𝓕.PSp N hB) 0 × (K'.pts → E2)) 𝓘(ℝ, E2) ∞ (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => D.pt K' hP q.2 z) (p₀, D.xi0 K' hP) :=
    ContMDiffAt.comp (p₀, D.xi0 K' hP) (f := fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => q.2 z) h1 (contDiff_pi.1 contDiff_snd z).contDiffAt.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, (𝓕.PSp N hB) 0 × (K'.pts → E2)) 𝓘(ℝ, E2) ((0 : ℕ) + 1) (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => (⟨_, D.pt K' hP q.2 z⟩ : (NodedSurface.sigma Y).S)) (p₀, D.xi0 K' hP) :=
    (ContMDiffAt.comp (g := fun y : (Y (preC D.e z.1)).S => (⟨_, y⟩ : (NodedSurface.sigma Y).S)) (p₀, D.xi0 K' hP) (contMDiff_sigmaMk' (k := ∞) _).contMDiffAt h2).of_le (by simp)
  have h4 : (⟨_, D.pt K' hP (D.xi0 K' hP) z⟩ : (NodedSurface.sigma Y).S) = ⟨_, D.yz K' hP z⟩ := congrArg (Sigma.mk (preC D.e z.1)) (D.pt_xi0 K' hP z)
  have h5 := contDiffAt_repVal (𝔅 := 𝓕.𝔅) (L := L) hβ 0 (v := fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => q.1.1) (z₀ := (p₀, D.xi0 K' hP)) (contDiff_fst.comp contDiff_fst).contDiffAt h3 hp
    (by rw [show D.pt K' hP (D.xi0 K' hP) z = D.yz K' hP z from D.pt_xi0 K' hP z]; exact (mem_dom_iff_member hp hO).2 ((D.start _).mem_dom _)) (h4 ▸ hy0)
    (b := flo hB ⟨_, D.pt K' hP (D.xi0 K' hP) z⟩) rfl
  have h6 : ContinuousAt (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => Θ (repVal 𝓕.𝔅 L β q.1.1 ⟨_, D.pt K' hP q.2 z⟩).2) (p₀, D.xi0 K' hP) := hΘ.continuous.continuousAt.comp h5.snd.continuousAt
  refine h6.eventually ((K'.type z.1).C.ψ.open_source.mem_nhds ?_)
  change Θ (repVal 𝓕.𝔅 L β p₀.1 ⟨_, D.pt K' hP (D.xi0 K' hP) z⟩).2 ∈ _
  rw [h4]; exact hs

theorem eventually_isReg (hβ : IsCutoff β) (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hΦ : D.IsLift (A' := A') Φ)
    (hs : ∀ z : K'.pts, Θ (repVal 𝓕.𝔅 L β p₀.1 ⟨_, D.yz K' hP z⟩).2 ∈ (K'.type z.1).C.ψ.source) : ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), D.IsReg K' hP Φ q := by
  have ho : IsOpen (B.punct ∪ (NodedSurface.sigma Y).nodalPts)ᶜ := ((hB.finite_punct).union (NodedSurface.sigma Y).finite_nodalPts).isClosed.isOpen_compl
  have hfst : Tendsto (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => q.1) (𝓝 (p₀, D.xi0 K' hP)) (𝓝 p₀) := continuousAt_fst
  have hfst' : Tendsto (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => q.1.1) (𝓝 (p₀, D.xi0 K' hP)) (𝓝 p₀.1) := (continuous_fst.comp continuous_fst).continuousAt
  have hr : Tendsto (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => q.1.1.1) (𝓝 (p₀, D.xi0 K' hP)) (𝓝 p₀.1.1) := (continuous_fst.comp (continuous_fst.comp continuous_fst)).continuousAt
  have hw := D.tendsto_w K' hP hp.mem hO
  have hmk : ∀ c : I, Continuous fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S) := fun c => (contMDiff_sigmaMk' (k := ∞) c).continuous
  -- the points off the special points, and the floors
  have hnear : ∀ (c : I) {f : (𝓕.PSp N hB) 0 × (K'.pts → E2) → (Y c).S} {y₀ : (Y c).S}, Tendsto f (𝓝 (p₀, D.xi0 K' hP)) (𝓝 y₀) →
      (⟨c, y₀⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts →
      ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), (⟨c, f q⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts ∧ B.floor ⟨c, f q⟩ = B.floor ⟨c, y₀⟩ := fun c f y₀ hf h0 => by
    have h1 := ((hmk c).tendsto y₀).comp hf
    filter_upwards [h1.eventually (ho.mem_nhds h0), h1.eventually (hB.eventually_nhds fun h => h0 (Or.inl h))] with q a1 a2 using ⟨a1, a2.2⟩
  have hyd : ∀ z : K'.pts, D.yz K' hP z ∈ (𝓕.S.G _).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) _) := fun z => (D.start _).mem_dom _
  have hyn : ∀ z : K'.pts, D.yz K' hP z ∉ nodalPts (Y (preC D.e z.1)) := fun z => (D.start _).not_nodal _
  have hzd : ∀ z : K'.pts, preQ D.e z.1 ∈ (𝓕'.S.G _).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') _) := fun z => 𝓕'.T.marks_dom _ _ (D.mem_marks K' hP z)
  have hy0 : ∀ z : K'.pts, (⟨_, D.yz K' hP z⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun z h => h.elim
    (fun h => K'.notMem_punct z.2 (K'.self_mem z.2) (pre_eq D.e z.1 ▸ (S.punct _ _ (hyd z) _ _ (hzd z) (D.ψ_yz hP z)).2 h)) fun h => hyn z (mem_nodalPts_sigma.1 h)
  have hυ0 : ∀ i, ∀ υ ∈ A'.Υ i, (⟨_, Φ υ ((𝓕.parO p₀ (preC D.e υ)).1, ptZero (D.y _))⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun i υ hυ h => by
    obtain ⟨a1, a2, a3⟩ := hΦ.base D hυ
    exact h.elim (fun h => A'.off i υ hυ (pre_eq D.e υ ▸ (S.punct _ _ a1 _ _ a2 a3).2 h)) fun h => hΦ.off i υ hυ (mem_nodalPts_sigma.1 h)
  have hΦt : ∀ i, ∀ υ ∈ A'.Υ i, Tendsto (fun q => Φ υ (D.w K' q (preC D.e υ))) (𝓝 (p₀, D.xi0 K' hP)) (𝓝 (Φ υ ((𝓕.parO p₀ (preC D.e υ)).1, ptZero (D.y _)))) := fun i υ hυ =>
    (hΦ.smooth i υ hυ).self_of_nhds.continuousAt.tendsto.comp (hw _)
  have e1 := hfst'.eventually hp.eventually
  have e2 := hfst.eventually (𝓕.eventually_famPar_mem_of_mem hp.mem hO)
  have e3 : ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), ∀ z : K'.pts, q.2 z ∈ (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).target := eventually_all.2 fun z =>
    ((continuous_apply z).comp continuous_snd).continuousAt.eventually ((chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).open_target.mem_nhds (mem_chart_target E2 _))
  have e4 := eventually_all.2 fun z => D.eventually_pt_mem_dom hP hp.mem hO z
  have e5 := eventually_all.2 fun z => hnear _ (D.tendsto_pt hP z) (hy0 z)
  have e6 := eventually_all.2 fun z => D.eventually_src hP hβ hΘ hp hO z (hy0 z) (hs z)
  have e7 : ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), ∀ i, ∀ υ ∈ A'.Υ i, ContMDiffAt 𝓘(ℝ, D.WSp (preC D.e υ)) 𝓘(ℝ, E2) ∞ (Φ υ) (D.w K' q _) :=
    eventually_all.2 fun i => (Finset.eventually_all _).2 fun υ hυ => (hw _).eventually (hΦ.smooth i υ hυ)
  have e8 := eventually_all.2 fun i => (Finset.eventually_all _).2 fun υ hυ => (hw _).eventually (hΦ.val i υ hυ)
  have e9 := eventually_all.2 fun i => (Finset.eventually_all _).2 fun υ hυ => hnear _ (hΦt i υ hυ) (hυ0 i υ hυ)
  have e10 : ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), ∀ z : K'.pts, ∀ υ ∈ A'.Υ (flo hB' z.1),
      floorIndex q.1.1.1 (B.floor ⟨_, D.yz K' hP z⟩) = floorIndex q.1.1.1 (B.floor ⟨_, Φ υ ((𝓕.parO p₀ (preC D.e υ)).1, ptZero (D.y _))⟩) :=
    eventually_all.2 fun z => (Finset.eventually_all _).2 fun υ hυ => hr.eventually (eventually_floorIndex_eq (by
      obtain ⟨a1, a2, a3⟩ := hΦ.base D hυ
      rw [← S.floor _ _ (hyd z) _ _ (hzd z) (D.ψ_yz hP z), ← S.floor _ _ a1 _ _ a2 a3, pre_eq D.e z.1, pre_eq D.e υ, A'.floor _ υ hυ]
      rfl))
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] with q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  exact ⟨a1, a2, a3, a4, fun z => (a5 z).1, fun z => (a5 z).2, a6, a7, fun i υ hυ => (a8 i υ hυ).1, fun i υ hυ => (a8 i υ hυ).2, fun i υ hυ => (a9 i υ hυ).1,
    fun z υ hυ => (a10 z υ hυ).trans (congrArg (floorIndex q.1.1.1) (a9 _ υ hυ).2.symm)⟩

/-- **`E'` is of class `C^{m+1}` in `(p, x)` on level `m`**, for every `m`, near the points over one neighbourhood of `(p₀, x₀)` on level `0`. -/
theorem eventually_contDiffAt_fn (hβ : IsCutoff β) (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O)
    (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) (hs : ∀ z : K'.pts, Θ (repVal 𝓕.𝔅 L β p₀.1 ⟨_, D.yz K' hP z⟩).2 ∈ (K'.type z.1).C.ψ.source) :
    ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), ∀ (m : ℕ) (p : (𝓕.PSp N hB) m), (𝓕.PSp N hB).toBase m p = q.1 →
      ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => D.fn K' hP ((𝓕.PSp N hB).toBase m q.1, q.2)) (p, q.2) := by
  obtain ⟨Φ, hΦ⟩ := D.exists_isLift hA
  filter_upwards [(D.eventually_isReg hP hβ hΘ hp hO hΦ hs).eventually_nhds] with q h2 m p hp
  obtain ⟨p₁, ξ⟩ := q
  subst hp
  have h3 : ContinuousAt (fun q : (𝓕.PSp N hB) m × (K'.pts → E2) => ((𝓕.PSp N hB).toBase m q.1, q.2)) (p, ξ) :=
    ((((𝓕.PSp N hB).toBase m).continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
  exact (IsReg.contDiffAt_loc D hP hβ hΘ m (q := (p, ξ)) h2.self_of_nhds).congr_of_eventuallyEq ((h3.eventually h2).mono fun q h => h.fn_eq D hP hβ)

end MoveData

end BuildingFamily

end SFT
