import SFT.Perturbation.PieceFormsSide
import SFT.Perturbation.PieceFormsInverse
import SFT.Perturbation.DecompositionEnds

/-!
# The transport of forms from the pieces to the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 13; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6; blueprint for the
consistent perturbations, D1.7 (κ4).

Let `𝔛` be the pieces of the building of a chart `X`, `z = (τ, p)`, and `q` the member of the family of the piece `b` with the parameters which belong to `z`.  The embedding `Θ` of a part of the surface of `q` into
the surface of `p` is given by `ϑ_z`, before gluing.

* `PieceInput.PiecePt`: the points `z` with a member `q` and such an embedding, which is `ϑ_z ∘ e_b` on the open set `K`.
* `PieceInput.pieceSideFam`: the family of the inverse maps, from the surfaces of `X` to those of the piece.
* **`PieceInput.isSmoothAt_piece`**: the hypotheses of `SideRules.lean`, for every cut-off `μ` with support in `e_b(K)` which is `1` near the nodal points in its support; `K` contains no free puncture of the piece.
* **`PieceInput.exists_pushOp`**: the operators `B(z)` from the forms over the piece to the forms over `X`, sc-smooth in `z = (τ, p)` for both filtrations, `B(z) η = μ · (Θ⁻¹)^* η`.

The pieces need not be connected.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {K : Type} (𝔛 : PieceInput X K) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} (Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

namespace PieceInput

/-! ## 1. The parameters of the members -/

/-- The nodal pairs of a piece are nodes on its floors. -/
def floorNode (b : K) (i : (𝔛.fam b).Srf.nodes) : FloorNode (𝔛.C b) := ⟨i.1, i.2, by
  obtain ⟨⟨c, x⟩, hx⟩ : ∃ y : Σ c, nodalPts (𝔛.Y' b c), i.1 = s((⟨y.1, y.2.1⟩ : (NodedSurface.sigma (𝔛.Y' b)).S), ⟨y.1, (partner y.2).1⟩) := by
    obtain ⟨p, hp⟩ := i
    induction p using Sym2.inductionOn with
    | _ y y' =>
      obtain ⟨c, x, h1, h2⟩ := mem_nodes_sigma.1 hp
      exact ⟨⟨c, x⟩, congrArg₂ (fun a b => s(a, b)) h1 h2⟩
  have hB : (𝔛.C b).IsBuilding 3 (δ.δ 0).δ := 𝔛.hC b
  rw [hx]
  exact (RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) X.hB x).choose_spec.choose_spec.2.2.2.2⟩

/-- The gluing parameters of the necks of the members, as functions of `z`. -/
def neckPar (b : K) (z : Λ × X.Sp 0) (i : (𝔛.fam b).Srf.nodes) : ℂ := nodeB S (𝔛.e b) z (𝔛.floorNode b i)

/-- **The parameters** `(((a, v), τ), a'), (a, (v', v)))` at `z = (τ, p)`. -/
def pushPars (b : K) (z : Λ × X.Sp 0) : SidePar (𝔛.fam b).Srf.nodes X.toFam.Srf.nodes (BPar X.𝓕 Λ) (𝔛.𝓕' b).DefPar X.𝓕.DefPar :=
  (((X.𝓕.famPar z.2, z.1), 𝔛.neckPar S b z), (hatPar z.2.1, (pieceDef S (𝔛.lam b) z, z.2.2)))

/-- **The parameters are sc-smooth** near `(τ₀, centre)`. -/
theorem exists_isScSmooth_pushPars (b : K) : ∃ O : Set (Λ × X.Sp 0), IsOpen O ∧ (τ₀, X.center) ∈ O ∧
    IsScSmooth (E := X.𝓕.TSp Λ X.N X.hB) (F := ScBanach.const (SidePar (𝔛.fam b).Srf.nodes X.toFam.Srf.nodes (BPar X.𝓕 Λ) (𝔛.𝓕' b).DefPar X.𝓕.DefPar)) O (𝔛.pushPars S b) := by
  obtain ⟨O₁, a1, a2, a3⟩ := exists_isScSmooth_opPar (𝓕' := 𝔛.𝓕' b) (𝓕 := X.𝓕) (hB := X.hB) S (𝔛.lam b) X.v₀
  obtain ⟨O₂, b1, b2, -, b4⟩ := exists_isScSmooth_nodeB (𝓕 := X.𝓕) (hB := X.hB) S (𝔛.hC b) (𝔛.hR b) X.v₀
  have hO₃ : IsOpen {z : Λ × X.Sp 0 | z.2.1 ∈ glueOpen X.hB} := (isOpen_glueOpen X.hB).preimage (continuous_fst.comp continuous_snd)
  have hO := (a1.inter b1).inter hO₃
  have hd := isScDomain_open (X := X.𝓕.TSp Λ X.N X.hB) hO
  have s1 : IsScSmooth (E := X.𝓕.TSp Λ X.N X.hB) (F := ScBanach.const (BPar X.𝓕 Λ × (X.𝓕.DefPar × (𝔛.𝓕' b).DefPar))) ((O₁ ∩ O₂) ∩ {z : Λ × X.Sp 0 | z.2.1 ∈ glueOpen X.hB}) (opPar S (𝔛.lam b)) :=
    IsScSmooth.of_subset hd (fun z hz => hz.1.1) a3
  have s2 := IsScSmooth.of_subset hd (fun z hz => hz.1.2) b4
  have lin : ∀ {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] (T : V →L[ℝ] V') {f : Λ × X.Sp 0 → V} {O : Set (Λ × X.Sp 0)} (hO : IsScDomain (X.𝓕.TSp Λ X.N X.hB) O),
      IsScSmooth (E := X.𝓕.TSp Λ X.N X.hB) (F := ScBanach.const V) O f → IsScSmooth (E := X.𝓕.TSp Λ X.N X.hB) (F := ScBanach.const V') O fun z => T (f z) := by
    intro V V' _ _ _ _ _ _ T f O hO h
    have : FiniteDimensional ℝ ((ScBanach.const V') 0) := inferInstanceAs (FiniteDimensional ℝ V')
    exact IsScSmooth.comp hO (isScDomain_univ _) (isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const V') (isScDomain_univ _) T.contDiff.contDiffOn) h (mapsTo_univ _ _)
  have s3 : IsScSmooth (E := X.𝓕.TSp Λ X.N X.hB) (F := ScBanach.const (X.toFam.Srf.nodes → ℂ)) ((O₁ ∩ O₂) ∩ {z : Λ × X.Sp 0 | z.2.1 ∈ glueOpen X.hB}) fun z => hatPar z.2.1 :=
    ChartData.isScSmooth_hatPar_of hd ((ScBanach.prodSndOp (ScBanach.const Λ) (X.𝓕.PSp X.N X.hB)).isScSmooth hd) fun z hz => hz.2
  have t1 := lin (ContinuousLinearMap.fst ℝ (BPar X.𝓕 Λ) (X.𝓕.DefPar × (𝔛.𝓕' b).DefPar)) hd s1
  have t2 := lin ((ContinuousLinearMap.snd ℝ X.𝓕.DefPar (𝔛.𝓕' b).DefPar).comp (ContinuousLinearMap.snd ℝ (BPar X.𝓕 Λ) (X.𝓕.DefPar × (𝔛.𝓕' b).DefPar))) hd s1
  have t3 := lin ((ContinuousLinearMap.fst ℝ X.𝓕.DefPar (𝔛.𝓕' b).DefPar).comp (ContinuousLinearMap.snd ℝ (BPar X.𝓕 Λ) (X.𝓕.DefPar × (𝔛.𝓕' b).DefPar))) hd s1
  have t4 := lin (ContinuousLinearMap.pi fun i : (𝔛.fam b).Srf.nodes => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FloorNode (𝔛.C b) => ℂ) (𝔛.floorNode b i)) hd s2
  exact ⟨_, hO, ⟨⟨a2, b2⟩, (center_glueReg (𝓕 := X.𝓕) X.v₀).mem⟩, isScSmooth_constPair hd (isScSmooth_constPair hd t1 t4) (isScSmooth_constPair hd s3 (isScSmooth_constPair hd t2 t3))⟩

/-! ## 2. The family of the inverse maps -/

variable [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q] [Finite K]

/-- **The points `z = (τ, p)`** with a member `q` of the family of the piece `b`, which has the parameters belonging to `z`, and with an embedding `Θ` of a part of the surface of `q` into the surface of `p`, which is given by `ϑ_z ∘ e_b` at the points of `K` which are used, for the radius `R`. -/
structure PiecePt (b : K) (V : Set (𝔛.fam b).Srf.S) (R : ℝ) where
  z : Λ × X.Sp 0
  nice : X.toFam.Nice z.2
  q : (𝔛.fam b).Sp 0
  nice' : (𝔛.fam b).Nice q
  a : q.1.2.1 = nodeB S (𝔛.e b) z
  v : q.2 = pieceDef S (𝔛.lam b) z
  emb : SideEmb ((𝔛.fam b).side q nice') (X.toFam.side z.2 nice)
  raw : ∀ y ∈ V, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → ∀ y', RawTo S z (𝔛.e b y) y' →
    y ∈ ((𝔛.fam b).side q nice').dom ∧ (𝔛.fam b).pr q y ∈ emb.V ∧ emb.Θ ((𝔛.fam b).pr q y) = X.toFam.pr z.2 y'

variable {𝔛 Γf Γf' S} {b : K} {V : Set (𝔛.fam b).Srf.S} {R : ℝ}

instance : TopologicalSpace (𝔛.PiecePt Γf S b V R) := TopologicalSpace.induced PiecePt.z inferInstance

theorem continuous_z : Continuous (PiecePt.z : 𝔛.PiecePt Γf S b V R → Λ × X.Sp 0) := continuous_induced_dom

theorem PiecePt.hatPar_eq (t : 𝔛.PiecePt Γf S b V R) : hatPar t.q.1 = 𝔛.neckPar S b t.z := funext fun i =>
  (hatPar_node t.q.1 (𝔛.floorNode b i)).trans (congrFun t.a _)

variable (𝔛 Γf S b V R) in
/-- **The family of the inverse maps**, from the surfaces of `X` to those of the members of the piece. -/
def pieceSideFam [hne : Nonempty (𝔛.fam b).Srf.S] : SideFam (𝔛.fam b).Nk X.toFam.Nk (𝔛.PiecePt Γf S b V R) (BPar X.𝓕 Λ) (𝔛.𝓕' b).DefPar X.𝓕.DefPar where
  𝔊 t := (𝔛.fam b).side t.q t.nice'
  𝔊' t := X.toFam.side t.z.2 t.nice
  𝔪 t := haveI : Nonempty ((𝔛.fam b).side t.q t.nice').S₁.S := hne.map ((𝔛.fam b).side t.q t.nice').π
    t.emb.inv
  θ t := (X.𝓕.famPar t.z.2, t.z.1)
  v t := t.q.2
  v' t := t.z.2.2
  𝔨 := (𝔛.𝓕' b).strF
  𝔨' := X.𝓕.strF
  hκ t := CenterFam.str_eq (A := 𝔛.fam b) t.nice'.par
  hκ' t := CenterFam.str_eq (A := X.toFam) t.nice.par

variable [hne : Nonempty (𝔛.fam b).Srf.S]

theorem pushPars_eq (t : 𝔛.PiecePt Γf S b V R) : (𝔛.pieceSideFam Γf S b V R).pars t = 𝔛.pushPars S b t.z :=
  Prod.ext (Prod.ext rfl t.hatPar_eq) (Prod.ext rfl (Prod.ext t.v rfl))

/-- Corresponding points. -/
theorem PiecePt.rel (t : 𝔛.PiecePt Γf S b V R) {y : (𝔛.fam b).Srf.S} {y' : X.toFam.Srf.S} (hy : y ∈ V) (hd : 𝔛.e b y ∈ (rawPairs X.B (rawConst S t.z)).dom (rawDiscs S Γf t.z) R univ) (h : RawTo S t.z (𝔛.e b y) y') :
    y ∈ ((𝔛.pieceSideFam Γf S b V R).𝔊 t).dom ∧ ((𝔛.pieceSideFam Γf S b V R).𝔪 t).Rel y y' := by
  obtain ⟨h1, h2, h3⟩ := t.raw y hy hd y' h
  have : Nonempty ((𝔛.fam b).side t.q t.nice').S₁.S := hne.map ((𝔛.fam b).side t.q t.nice').π
  exact ⟨h1, t.emb.rel h2 h3⟩

theorem eventually_z {t₀ : 𝔛.PiecePt Γf S b V R} (h₀ : t₀.z = (τ₀, X.center)) {P : Λ × X.Sp 0 → Prop} (h : ∀ᶠ z in 𝓝 (τ₀, X.center), P z) : ∀ᶠ t in 𝓝 t₀, P t.z :=
  (continuous_z.tendsto t₀).eventually (h₀ ▸ h)

theorem continuousAt_pushPars {t₀ : 𝔛.PiecePt Γf S b V R} (h₀ : t₀.z = (τ₀, X.center)) : ContinuousAt (𝔛.pieceSideFam Γf S b V R).pars t₀ := by
  obtain ⟨O, o1, o2, o3⟩ := 𝔛.exists_isScSmooth_pushPars S b
  have h1 : ContinuousAt (𝔛.pushPars S b) t₀.z := by rw [h₀]; exact (continuousOn_of_isScSmooth o3).continuousAt (o1.mem_nhds o2)
  have h2 : (𝔛.pieceSideFam Γf S b V R).pars = fun t => 𝔛.pushPars S b t.z := funext pushPars_eq
  rw [h2]
  exact ContinuousAt.comp (g := 𝔛.pushPars S b) (f := PiecePt.z) (x := t₀) h1 continuous_z.continuousAt

theorem continuousAt_theta {t₀ : 𝔛.PiecePt Γf S b V R} (h₀ : t₀.z = (τ₀, X.center)) : ContinuousAt (𝔛.pieceSideFam Γf S b V R).θ t₀ :=
  ContinuousAt.comp (g := fun q : SidePar (𝔛.fam b).Srf.nodes X.toFam.Srf.nodes (BPar X.𝓕 Λ) (𝔛.𝓕' b).DefPar X.𝓕.DefPar => q.1.1) (f := (𝔛.pieceSideFam Γf S b V R).pars) (x := t₀)
    (continuous_fst.comp continuous_fst).continuousAt (continuousAt_pushPars h₀)

theorem theta_center {t₀ : 𝔛.PiecePt Γf S b V R} (h₀ : t₀.z = (τ₀, X.center)) : (𝔛.pieceSideFam Γf S b V R).θ t₀ = ((0, τ₀) : BPar X.𝓕 Λ) := by
  change ((X.𝓕.famPar t₀.z.2, t₀.z.1) : BPar X.𝓕 Λ) = _
  rw [h₀]; exact Prod.ext (funext fun c => X.𝓕.famPar_zero X.v₀ c) rfl

/-! ## 3. The hypotheses at `(τ₀, centre)` -/

/-- A nodal point of `B` which comes from a point of a piece that is not a free puncture is nodal in the piece, and the coordinates there are not changed. -/
theorem inner_of_mem (h𝔇 : PieceDiscs 𝔛 D Γf Γf') {b : K} {y : (𝔛.fam b).Srf.S} (hy : y ∉ (𝔛.C b).neg ∪ (𝔛.C b).pos) {c : X.I} {x : nodalPts (X.Y c)} (h : 𝔛.e b y = ⟨c, x.1⟩) :
    y ∈ (𝔛.fam b).Srf.nodalPts ∧ (∀ w ∈ OΛ c, ∀ z, ((D c).Γ x).G (w, z) = z) ∧ ∀ w ∈ OΛ c, ∀ z, ((D c).Γ (partner x)).G (w, z) = z := by
  have h1 : (.inl ⟨c, x⟩ : RawEnd X.B) ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI := by
    by_contra h2
    exact hy (exists_free_of_pt 𝔛.hC 𝔛.hR 𝔛.hI X.hB h2 h)
  have h1' := h1
  obtain ⟨b', ⟨c', x'⟩, h2⟩ := h1
  obtain ⟨c₁, x₁, h3, h4, h5, h6, -⟩ := RawEnd.map_inl (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') X.hB x'
  obtain ⟨rfl, h7⟩ := Sigma.mk.inj (Sum.inl_injective (h4.symm.trans h2))
  obtain rfl := eq_of_heq h7
  refine ⟨?_, h𝔇.inner _ _ h1', h𝔇.inner _ _ ⟨b', ⟨c', partner x'⟩, h5⟩⟩
  obtain ⟨rfl, h8⟩ := Sigma.mk.inj (𝔛.inj (show (fun x : Σ b, (NodedSurface.sigma (𝔛.Y' b)).S => 𝔛.e x.1 x.2) ⟨b', ⟨c', x'.1⟩⟩ = (fun x : Σ b, (NodedSurface.sigma (𝔛.Y' b)).S => 𝔛.e x.1 x.2) ⟨b, y⟩ from h3.trans h.symm))
  rw [← eq_of_heq h8]
  exact mem_nodalPts_sigma.2 x'.2

/-- The constants of the necks. -/
theorem gluingConst_neckPar {b : K} {z : Λ × X.Sp 0} {i : (𝔛.fam b).Srf.nodes} {y : (𝔛.fam b).Srf.S} (hy : y ∈ i.1) {c : X.I} {x : nodalPts (X.Y c)} (h : 𝔛.e b y = ⟨c, x.1⟩) :
    gluingConst (𝔛.neckPar S b z i) = (S c).cst (splitPar X.𝓕 c z) (nodeOf x) := by
  refine congrArg gluingConst ?_
  set k := 𝔛.floorNode b i with hk
  have hB : (𝔛.C b).IsBuilding 3 (δ.δ 0).δ := 𝔛.hC b
  obtain ⟨y', hy'⟩ := Sym2.mem_iff_exists.1 hy
  have hm : s(y, y') ∈ (NodedSurface.sigma (𝔛.Y' b)).nodes := hy' ▸ i.2
  have hn : nodeL k = y ∨ nodeL k = y' := by
    have h1 : nodeL k ∈ i.1 := nodeL_mem k
    rw [hy'] at h1; exact Sym2.mem_iff.1 h1
  rcases hn with h1 | h1
  · exact nodeB_eq S z k ((congrArg (𝔛.e b) h1).trans h)
  · obtain ⟨c₁, x₁, h2, h3⟩ := mem_nodes_sigma.1 ((𝔛.hR b).node _ _ ⟨hm, by
      rcases (𝔛.hC b).floor_node _ _ hm with a | a
      · exact a
      · exact a.elim (fun a => isEmptyElim (⟨(_, _), a⟩ : IfacePair (𝔛.C b))) fun a => isEmptyElim (⟨(_, _), a⟩ : IfacePair (𝔛.C b))⟩).1
    rw [h] at h2
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj h2
    obtain rfl : x = x₁ := Subtype.ext (eq_of_heq h4)
    exact (nodeB_eq S z k (x := partner x) ((congrArg (𝔛.e b) h1).trans h3)).trans (congrArg ((S c).b (splitPar X.𝓕 c z)) (nodeOf_partner x))

/-- **Representatives of the inverse maps** near a point which is not nodal. -/
theorem exists_pieceCore (hV : IsOpen V) (hR : 0 < R) {t₀ : 𝔛.PiecePt Γf S b V R} (h₀ : t₀.z = (τ₀, X.center)) {y₀ : X.Srf.S} (hs : y₀ ∈ 𝔛.e b '' V) (hw : y₀ ∉ X.Srf.nodalPts) :
    ∃ G : BPar X.𝓕 Λ × X.Srf.S → (𝔛.fam b).Srf.S, (∀ᶠ q in 𝓝 ((𝔛.pieceSideFam Γf S b V R).θ t₀, y₀), ContMDiffAt (𝓘(ℝ, BPar X.𝓕 Λ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G q) ∧
      ∀ᶠ z in 𝓝 (t₀, y₀), G ((𝔛.pieceSideFam Γf S b V R).θ z.1, z.2) ∈ ((𝔛.pieceSideFam Γf S b V R).𝔊 z.1).dom ∧ ((𝔛.pieceSideFam Γf S b V R).𝔪 z.1).Rel (G ((𝔛.pieceSideFam Γf S b V R).θ z.1, z.2)) z.2 := by
  obtain ⟨c, y₀⟩ := y₀
  obtain ⟨y₁, hy₁, e₁⟩ := hs
  have h2 : y₀ ∉ nodalPts (X.Y c) := fun h => hw (mem_nodalPts_sigma.2 h)
  obtain ⟨G₀, g1, g2, g3⟩ := (S c).exists_rawInverse h2
  have hθ := theta_center h₀
  -- the inverse on the piece `c`, with values in the surface of the piece `b`
  let 𝔢 := HolEmb.ofIsEmb (𝔛.hR b).emb y₁
  let l : BPar X.𝓕 Λ → Λ × (X.𝓕.T.F c).Param := fun w => (w.2, w.1 c)
  have dl : ContDiff ℝ ∞ l := contDiff_snd.prodMk ((ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (X.𝓕.S.G c).Param) c).contDiff.comp contDiff_fst)
  have tP : Tendsto (fun q : BPar X.𝓕 Λ × (X.Y c).S => (l q.1, q.2)) (𝓝 (((0, τ₀) : BPar X.𝓕 Λ), y₀)) (𝓝 (((τ₀, 0) : Λ × (X.𝓕.T.F c).Param), y₀)) :=
    ((dl.continuous.comp continuous_fst).prodMk continuous_snd).tendsto (((0, τ₀) : BPar X.𝓕 Λ), y₀)
  have f1 : ∀ᶠ q in 𝓝 (((0, τ₀) : BPar X.𝓕 Λ), y₀), ContMDiffAt (𝓘(ℝ, BPar X.𝓕 Λ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : BPar X.𝓕 Λ × (X.Y c).S => G₀ (l q.1, q.2)) q := by
    filter_upwards [tP.eventually g2] with q hq
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, Λ × (X.𝓕.T.F c).Param).prod 𝓘(ℝ, E2)) (g := G₀) (f := fun q : BPar X.𝓕 Λ × (X.Y c).S => (l q.1, q.2)) q hq
      ((dl.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd)
  obtain ⟨G, a1, a2⟩ := exists_pieceComp (Y := X.Y) (Y' := X.Y) (c := c) (c' := c) (A := ℝ) (a₀ := 0) (ρ := fun q : ℝ × X.Srf.S => q.2) f1 (Eventually.of_forall fun _ => contMDiffAt_snd)
  have k0 : G ((((0, τ₀) : BPar X.𝓕 Λ), 0), inPiece X.Y c y₀) = 𝔛.e b y₁ := (a2 _ _ _).trans ((congrArg (inPiece X.Y c) g1).trans e₁.symm)
  have c0 := a1.self_of_nhds.continuousAt
  have hr : range (𝔛.e b) ∈ 𝓝 (𝔛.e b y₁) := (𝔛.hR b).emb.emb.isOpen_range.mem_nhds ⟨y₁, rfl⟩
  have t1 : Tendsto (fun q : BPar X.𝓕 Λ × X.Srf.S => (((q.1, (0 : ℝ)), q.2) : (BPar X.𝓕 Λ × ℝ) × X.Srf.S)) (𝓝 ((0, τ₀), inPiece X.Y c y₀)) (𝓝 (((0, τ₀), 0), inPiece X.Y c y₀)) :=
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).tendsto (((0, τ₀) : BPar X.𝓕 Λ), inPiece X.Y c y₀)
  have c1 : Tendsto (fun q : BPar X.𝓕 Λ × X.Srf.S => G ((q.1, 0), q.2)) (𝓝 ((0, τ₀), inPiece X.Y c y₀)) (𝓝 (𝔛.e b y₁)) := by
    have := c0.tendsto.comp t1
    rwa [k0] at this
  refine ⟨fun q => 𝔢.g (G ((q.1, 0), q.2)), ?_, (eventually_piece (Y := X.Y)).2 ?_⟩
  · rw [hθ]
    filter_upwards [t1.eventually a1, c1.eventually hr] with q hq hq'
    obtain ⟨y', hy'⟩ := hq'
    have s1 : ContMDiffAt (𝓘(ℝ, BPar X.𝓕 Λ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : BPar X.𝓕 Λ × X.Srf.S => G ((q.1, 0), q.2)) q :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, BPar X.𝓕 Λ × ℝ).prod 𝓘(ℝ, E2)) (g := G) (f := fun q : BPar X.𝓕 Λ × X.Srf.S => (((q.1, (0 : ℝ)), q.2) : (BPar X.𝓕 Λ × ℝ) × X.Srf.S)) q hq
        (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd)
    have s2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ 𝔢.g (G ((q.1, 0), q.2)) := by rw [← hy']; exact 𝔢.smooth_g y'
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := 𝔢.g) (f := fun q : BPar X.𝓕 Λ × X.Srf.S => G ((q.1, 0), q.2)) q s2 s1
  · -- the points near `y₀`
    have h1 : Tendsto (𝔛.pieceSideFam Γf S b V R).θ (𝓝 t₀) (𝓝 ((0, τ₀) : BPar X.𝓕 Λ)) := hθ ▸ (continuousAt_theta h₀).tendsto
    have h1' : Tendsto (fun z : 𝔛.PiecePt Γf S b V R × (X.Y c).S => (𝔛.pieceSideFam Γf S b V R).θ z.1) (𝓝 (t₀, y₀)) (𝓝 ((0, τ₀) : BPar X.𝓕 Λ)) := h1.comp (continuous_fst.tendsto (t₀, y₀))
    have t2 : Tendsto (fun z : 𝔛.PiecePt Γf S b V R × (X.Y c).S => ((𝔛.pieceSideFam Γf S b V R).θ z.1, z.2)) (𝓝 (t₀, y₀)) (𝓝 (((0, τ₀) : BPar X.𝓕 Λ), y₀)) :=
      h1'.prodMk_nhds (continuous_snd.tendsto (t₀, y₀))
    have t3 : Tendsto (fun z : 𝔛.PiecePt Γf S b V R × (X.Y c).S => ((𝔛.pieceSideFam Γf S b V R).θ z.1, inPiece X.Y c z.2)) (𝓝 (t₀, y₀)) (𝓝 (((0, τ₀) : BPar X.𝓕 Λ), inPiece X.Y c y₀)) :=
      h1'.prodMk_nhds (((isOpenEmbedding_inPiece c).continuous.tendsto y₀).comp (continuous_snd.tendsto (t₀, y₀)))
    have c2 := c1.comp t3
    -- a compact neighbourhood which consists of points that are not nodal
    have : LocallyCompactSpace X.Srf.S := ChartedSpace.locallyCompactSpace E2 _
    have hn : X.Srf.nodalPtsᶜ ∈ 𝓝 (𝔛.e b y₁) := X.Srf.finite_nodalPts.isClosed.isOpen_compl.mem_nhds fun h => h2 (mem_nodalPts_sigma.1 (e₁ ▸ h))
    obtain ⟨C₁, n1, n2, n3⟩ := local_compact_nhds hn
    have m1 := eventually_z h₀ (eventually_mem_rawDom (𝓕 := X.𝓕) S Γf X.v₀ n3 (fun q hq => n2 hq) hR)
    have m2 : 𝔛.e b '' V ∈ 𝓝 (𝔛.e b y₁) := ((𝔛.hR b).emb.emb.isOpenMap _ hV).mem_nhds ⟨y₁, hy₁, rfl⟩
    filter_upwards [c2.eventually m2, c2.eventually n1, (continuous_fst.tendsto (t₀, y₀)).eventually m1, (tP.comp t2).eventually g3] with z z1 z2 z3 z4
    obtain ⟨y', hy', hy''⟩ := z1
    have e2 : G (((𝔛.pieceSideFam Γf S b V R).θ z.1, 0), inPiece X.Y c z.2) = inPiece X.Y c (G₀ (splitPar X.𝓕 c z.1.z, z.2)) := a2 _ _ _
    change 𝔢.g (G (((𝔛.pieceSideFam Γf S b V R).θ z.1, 0), inPiece X.Y c z.2)) ∈ _ ∧ ((𝔛.pieceSideFam Γf S b V R).𝔪 z.1).Rel (𝔢.g (G (((𝔛.pieceSideFam Γf S b V R).θ z.1, 0), inPiece X.Y c z.2))) (inPiece X.Y c z.2)
    have e3 : 𝔛.e b y' = G (((𝔛.pieceSideFam Γf S b V R).θ z.1, 0), inPiece X.Y c z.2) := hy''
    have e4 : 𝔢.g (G (((𝔛.pieceSideFam Γf S b V R).θ z.1, 0), inPiece X.Y c z.2)) = y' := by rw [← e3]; exact 𝔢.left y'
    rw [e4]
    refine z.1.rel hy' (by rw [e3]; exact z3 _ z2) ?_
    rw [e3, e2]
    exact ⟨c, _, _, rfl, rfl, z4⟩

/-- **The normal form of the inverse maps** in a neck at which nothing is glued for `z = (τ₀, centre)`. -/
theorem exists_pieceNode (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hV : IsOpen V) (hfree : ∀ y ∈ V, y ∉ (𝔛.C b).neg ∪ (𝔛.C b).pos) (hR : 0 < R) {t₀ : 𝔛.PiecePt Γf S b V R} (h₀ : t₀.z = (τ₀, X.center))
    {q' : X.toFam.Srf.nodes × Bool} (hs : X.toFam.Nk.pt q' ∈ 𝔛.e b '' V) (hq : ((𝔛.pieceSideFam Γf S b V R).𝔊' t₀).a q'.1 = 0) :
    ∃ (q : (𝔛.fam b).Srf.nodes × Bool) (A Bf : BPar X.𝓕 Λ → ℂ) (U : BPar X.𝓕 Λ × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ᶠ w in 𝓝 ((𝔛.pieceSideFam Γf S b V R).θ t₀), ContDiffAt ℝ ∞ A w) ∧ (∀ᶠ w in 𝓝 ((𝔛.pieceSideFam Γf S b V R).θ t₀), ContDiffAt ℝ ∞ Bf w) ∧
      (∀ᶠ z in 𝓝 ((𝔛.pieceSideFam Γf S b V R).θ t₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) ∧ (∀ w, U (w, 0) = 0) ∧ ((𝔛.pieceSideFam Γf S b V R).𝔊 t₀).a q.1 = 0 ∧ ((𝔛.pieceSideFam Γf S b V R).𝔪 t₀).Rel ((𝔛.fam b).Nk.pt q) (X.toFam.Nk.pt q') ∧
      ∀ᶠ t in 𝓝 t₀, gluingConst (((𝔛.pieceSideFam Γf S b V R).𝔊 t).a q.1) = gluingConst (((𝔛.pieceSideFam Γf S b V R).𝔊' t).a q'.1) * Complex.exp (Bf ((𝔛.pieceSideFam Γf S b V R).θ t)) ∧
        ∀ z : ℂ, ‖z‖ < ρ → (gluingConst (((𝔛.pieceSideFam Γf S b V R).𝔊' t).a q'.1) ≠ 0 → ‖gluingConst (((𝔛.pieceSideFam Γf S b V R).𝔊' t).a q'.1)‖ / ρ < ‖z‖) →
          ((𝔛.pieceSideFam Γf S b V R).𝔪 t).Rel (((𝔛.fam b).Nk.φ q).symm (neckFactor A U ((𝔛.pieceSideFam Γf S b V R).θ t) (gluingConst (((𝔛.pieceSideFam Γf S b V R).𝔊' t).a q'.1)) z)) ((X.toFam.Nk.φ q').symm z) := by
  have hn' := nodePt_nodal X.hB q'
  obtain ⟨c, x, hx⟩ : ∃ c, ∃ x : nodalPts (X.Y c), X.toFam.Nk.pt q' = ⟨c, x.1⟩ := ⟨_, ⟨_, mem_nodalPts_sigma.1 hn'⟩, rfl⟩
  obtain ⟨y₁, hy₁, e₁⟩ := hs
  obtain ⟨i1, i2, i3⟩ := inner_of_mem h𝔇 (hfree y₁ hy₁) (e₁.trans hx)
  obtain ⟨q, hqy⟩ := CenterFam.exists_neck_eq (𝔛.fam b) i1
  obtain ⟨n1, n2⟩ := CenterFam.neck_piece (A := X.toFam) q' x hx
  have hqm : y₁ ∈ q.1.1 := hqy ▸ nodePt_mem (𝔛.fam b).hB q
  -- the disc at the node of the piece
  have hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → 𝔛.e b (((𝔛.fam b).Nk.φ q).symm ζ) = (X.𝓕.𝔅.chart (𝔛.e b y₁)).symm ζ := fun ζ hζ => by
    have h1 : (𝔛.fam b).Nk.φ q = (𝔛.𝓕' b).𝔅.chart y₁ := congrArg (𝔛.𝓕' b).𝔅.chart hqy
    rw [h1]
    exact 𝔛.hD b y₁ (Or.inr i1) ζ (mem_closedBall_zero_iff.2 hζ)
  -- the radius
  obtain ⟨r, r0, r1, r2, r3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ R ∧ ∀ ζ : ℂ, ‖ζ‖ < r → ((𝔛.fam b).Nk.φ q).symm ζ ∈ V := by
    have hh := ((𝔛.fam b).Nk.disk q).hol
    have h2 : ((𝔛.fam b).Nk.φ q).symm 0 = y₁ := by rw [← hh.2.1, ((𝔛.fam b).Nk.φ q).left_inv hh.1]; exact hqy
    have h3 : ContinuousAt ((𝔛.fam b).Nk.φ q).symm 0 := ((𝔛.fam b).Nk.φ q).continuousAt_symm (((𝔛.fam b).Nk.disk q).target (by simp))
    obtain ⟨r, a, b⟩ := Metric.eventually_nhds_iff.1 (h3.eventually (by rw [h2]; exact hV.mem_nhds hy₁))
    exact ⟨min r (min 1 R), lt_min a (lt_min one_pos hR), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), fun ζ hζ => b (by rw [dist_zero_right]; exact hζ.trans_le (min_le_left _ _))⟩
  obtain ⟨a, β, u, ρ, s1, s2, h1, h2, h3, h4, h5⟩ := (S c).exists_neckInverse x i2 i3 r0
  have hθ := theta_center h₀
  let l : BPar X.𝓕 Λ → Λ × (X.𝓕.T.F c).Param := fun w => (w.2, w.1 c)
  have dl : ContDiff ℝ ∞ l := contDiff_snd.prodMk ((ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (X.𝓕.S.G c).Param) c).contDiff.comp contDiff_fst)
  have pc : Tendsto l (𝓝 ((0, τ₀) : BPar X.𝓕 Λ)) (𝓝 (τ₀, 0)) := dl.continuous.tendsto ((0, τ₀) : BPar X.𝓕 Λ)
  have hc : ∀ t : 𝔛.PiecePt Γf S b V R, gluingConst (hatPar t.z.2.1 q'.1) = gluingConst ((splitPar X.𝓕 c t.z).2.1 (nodeOf x)) := fun t => by
    refine (n2 _ t.nice).symm.trans ?_
    have h6 : (X.𝓕.parO t.z.2 c).1.1 = (X.𝓕.famPar t.z.2 c).1 := congrArg Prod.fst (optO_val _ (t.nice.par c))
    exact congrArg (fun f : (X.Y c).nodes → ℂ => gluingConst (f (nodeOf x))) h6
  have hc' : ∀ t : 𝔛.PiecePt Γf S b V R, gluingConst (((𝔛.pieceSideFam Γf S b V R).𝔊 t).a q.1) = (S c).cst (splitPar X.𝓕 c t.z) (nodeOf x) := fun t => by
    change gluingConst (hatPar t.q.1 q.1) = _
    rw [t.hatPar_eq]; exact gluingConst_neckPar hqm (e₁.trans hx)
  -- the normal form, for the points `t`
  have key : ∀ᶠ t : 𝔛.PiecePt Γf S b V R in 𝓝 t₀, gluingConst (((𝔛.pieceSideFam Γf S b V R).𝔊 t).a q.1) = gluingConst (hatPar t.z.2.1 q'.1) * Complex.exp (β (l ((𝔛.pieceSideFam Γf S b V R).θ t))) ∧
      ∀ z : ℂ, ‖z‖ < ρ → (gluingConst (hatPar t.z.2.1 q'.1) ≠ 0 → ‖gluingConst (hatPar t.z.2.1 q'.1)‖ / ρ < ‖z‖) →
        ((𝔛.pieceSideFam Γf S b V R).𝔪 t).Rel (((𝔛.fam b).Nk.φ q).symm (neckFactor a u (l ((𝔛.pieceSideFam Γf S b V R).θ t)) (gluingConst (hatPar t.z.2.1 q'.1)) z)) ((X.toFam.Nk.φ q').symm z) := by
    filter_upwards [eventually_z h₀ ((tendsto_splitPar (𝓕 := X.𝓕) (τ₀ := τ₀) X.v₀ c).eventually h5), eventually_z h₀ (eventually_rawPar_mem S)] with t ht hO
    rw [hc, hc']
    refine ⟨ht.1, fun z hz hz' => ?_⟩
    obtain ⟨p1, p2, p3⟩ := ht.2 z hz hz'
    change ((𝔛.pieceSideFam Γf S b V R).𝔪 t).Rel (((𝔛.fam b).Nk.φ q).symm (neckFactor a u (splitPar X.𝓕 c t.z) (gluingConst ((splitPar X.𝓕 c t.z).2.1 (nodeOf x))) z)) _
    set ζ := neckFactor a u (splitPar X.𝓕 c t.z) (gluingConst ((splitPar X.𝓕 c t.z).2.1 (nodeOf x))) z
    have p1' : ‖ζ‖ < 1 := p1.trans_le r1
    have e2 := hdisc ζ p1'.le
    rw [e₁.trans hx] at e2
    refine (t.rel (r3 ζ p1) ?_ ?_).2
    · rw [e2]
      refine mem_rawDom_disc (x := .inl ⟨c, x⟩) (Γf' := Γf') (Γf := Γf) (S := S) hO h𝔇.inv p1' fun h0 => ?_
      have h7 : rawMap Γf D (rawPar S t.z) (.inl ⟨c, x⟩ : RawEnd X.B) ζ = ζ := i2 _ (hO c) ζ
      rw [h7]
      exact (p2 h0).trans_le (mul_le_mul_of_nonneg_right r2 (norm_nonneg _))
    · rw [n1]
      have h8 := (CenterFam.neck_piece (A := X.toFam) q' x hx).1 ζ
      have h9 : X.toFam.Nk.φ q' = X.𝓕.𝔅.chart ⟨c, x.1⟩ := congrArg X.𝓕.𝔅.chart hx
      rw [h9] at h8
      exact ⟨c, _, _, e2.trans h8, rfl, p3⟩
  have k0 := key.self_of_nhds
  have c0 : gluingConst (hatPar t₀.z.2.1 q'.1) = 0 := gluingConst_eq_zero_iff.2 hq
  refine ⟨q, fun w => a (l w), fun w => β (l w), fun z => u (l z.1, z.2), ρ, s1, s2, ?_, ?_, ?_, fun w => h4 _, ?_, ?_, key⟩
  · rw [hθ]; filter_upwards [pc.eventually h1] with w hw using ContDiffAt.comp (g := a) w hw dl.contDiffAt
  · rw [hθ]; filter_upwards [pc.eventually h2] with w hw using ContDiffAt.comp (g := β) w hw dl.contDiffAt
  · rw [hθ]
    have t2 : Tendsto (fun z : BPar X.𝓕 Λ × (ℂ × ℂ) => (l z.1, z.2)) (𝓝 (((0, τ₀) : BPar X.𝓕 Λ), 0)) (𝓝 ((τ₀, 0), 0)) := ((dl.continuous.comp continuous_fst).prodMk continuous_snd).tendsto (((0, τ₀) : BPar X.𝓕 Λ), (0 : ℂ × ℂ))
    filter_upwards [t2.eventually h3] with z hz
    exact ContDiffAt.comp (g := u) (f := fun z : BPar X.𝓕 Λ × (ℂ × ℂ) => (l z.1, z.2)) z hz ((dl.contDiffAt.comp z contDiffAt_fst).prodMk contDiffAt_snd)
  · refine gluingConst_eq_zero_iff.1 (k0.1.trans ?_)
    rw [c0, zero_mul]
  · have k1 := k0.2 0 (by rw [norm_zero]; exact s1) fun h => absurd c0 h
    have e1 : ∀ w c, neckFactor a u w c 0 = 0 := fun w c => zero_mul _
    have p0 : ∀ {S : NodedSurface} {W : EndSystem S} {I : Type} (N : W.Necks I) (q : I × Bool), N.pt q = (N.φ q).symm 0 := fun N q => by
      have h := (N.disk q).hol
      rw [← h.2.1, (N.φ q).left_inv h.1]
    rw [e1, ← p0, ← p0] at k1
    exact k1

/-- **The family of the inverse maps satisfies the hypotheses at `(τ₀, centre)`**, for every cut-off `μ` with support in `e_b(V)` which is `1` near the nodal points in its support. `V` contains no free puncture of the piece. -/
theorem isSmoothAt_piece (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hV : IsOpen V) (hfree : ∀ y ∈ V, y ∉ (𝔛.C b).neg ∪ (𝔛.C b).pos) (hR : 0 < R) {t₀ : 𝔛.PiecePt Γf S b V R} (h₀ : t₀.z = (τ₀, X.center))
    {μ : X.Srf.S → ℝ} (hμ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ) (hsupp : tsupport μ ⊆ 𝔛.e b '' V) (hnode : ∀ y ∈ tsupport μ, y ∈ X.Srf.nodalPts → ∀ᶠ z in 𝓝 y, μ z = 1) :
    (𝔛.pieceSideFam Γf S b V R).IsSmoothAt μ t₀ where
  cont := continuousAt_pushPars h₀
  smooth := by
    have e : (𝔛.pieceSideFam Γf S b V R).v t₀ = 0 := by change t₀.q.2 = 0; rw [t₀.v, h₀]; exact pieceDef_center S _ X.v₀
    rw [e]; exact (𝔛.𝓕' b).eventually_strF.mono fun _ h => h.1
  smooth' := by
    have e : (𝔛.pieceSideFam Γf S b V R).v' t₀ = 0 := by change t₀.z.2.2 = 0; rw [h₀]; rfl
    rw [e]; exact X.𝓕.eventually_strF
  cutoff := hμ
  supp y hy hs := by
    refine CenterFam.exists_neck_eq X.toFam ?_
    obtain ⟨y₁, h1, rfl⟩ := hsupp hs
    rcases (mem_pts_iff X.hB).1 hy with h | h
    · have h2 : y₁ ∈ (𝔛.C b).punct := ((𝔛.hR b).punct y₁).1 h
      rcases h2 with (h2 | ⟨z, h2⟩) | (h2 | ⟨z, h2⟩)
      · exact absurd (Or.inr h2) (hfree _ h1)
      · exact ((𝔛.hI b).false ⟨(_, _), h2⟩).elim
      · exact absurd (Or.inl h2) (hfree _ h1)
      · exact ((𝔛.hI b).false ⟨(_, _), h2⟩).elim
    · exact h
  core y₀ hs _ hw := exists_pieceCore hV hR h₀ (hsupp hs) fun h => hw ((mem_pts_iff X.hB).2 (Or.inr h))
  node q' hs hq := ⟨hnode _ hs (nodePt_nodal X.hB q'), exists_pieceNode h𝔇 hV hfree hR h₀ (hsupp hs) hq⟩

/-! ## 4. The operators -/

/-- **The transport of forms from a piece to the building**: there are operators `B(z)`, sc-smooth in `z = (τ, p)` for both filtrations near `(τ₀, centre)`, such that for every member with an embedding `Θ` as in `PiecePt` the form `B(z) η` is `μ · (Θ⁻¹)^* η`, at the points with `s < R/2 + 1`. -/
theorem exists_pushOp (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hV : IsOpen V) (hfree : ∀ y ∈ V, y ∉ (𝔛.C b).neg ∪ (𝔛.C b).pos) (hR : 0 < R) {t₀ : 𝔛.PiecePt Γf S b V R} (h₀ : t₀.z = (τ₀, X.center))
    {μ : X.Srf.S → ℝ} (hμ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ) (hsupp : tsupport μ ⊆ 𝔛.e b '' V) (hnode : ∀ y ∈ tsupport μ, y ∈ X.Srf.nodalPts → ∀ᶠ z in 𝓝 y, μ z = 1)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) :
    ∃ (N : Set (Λ × X.Sp 0)) (B : Λ × X.Sp 0 → ((𝔛.fam b).Wt.cform hJ 2 le_rfl) 0 →L[ℝ] (X.toFam.Wt.cform hJ 2 le_rfl) 0), IsOpen N ∧ (τ₀, X.center) ∈ N ∧
      ScFibMap (E := X.𝓕.TSp Λ X.N X.hB) (F := (𝔛.fam b).Wt.cform hJ 2 le_rfl) (F' := X.toFam.Wt.cform hJ 2 le_rfl) N B ∧
      ∀ t : 𝔛.PiecePt Γf S b V R, t.z ∈ N → ∀ v η', ((𝔛.pieceSideFam Γf S b V R).𝔪 t).Transported J₀ μ (evLin hJ (𝔛.fam b).Wt 2 le_rfl 0 v) η' →
        ∀ y ∈ X.toFam.Nk.mid (hatPar t.z.2.1), evLin hJ X.toFam.Wt 2 le_rfl 0 (B t.z v) y = η' y := by
  obtain ⟨O, B, b1, b2, b3, b4⟩ := (isSmoothAt_piece h𝔇 hV hfree hR h₀ hμ hsupp hnode).exists_operator hJ X.hβ
  obtain ⟨N₁, n1, n2, n3⟩ := 𝔛.exists_isScSmooth_pushPars S b
  obtain ⟨u, u1, u2⟩ := (mem_nhds_induced (PiecePt.z : 𝔛.PiecePt Γf S b V R → Λ × X.Sp 0) t₀ _).1 b4
  rw [h₀] at u1
  obtain ⟨V', v1, v2, v3⟩ := _root_.mem_nhds_iff.1 u1
  have q1 : IsOpen (N₁ ∩ 𝔛.pushPars S b ⁻¹' O) := (continuousOn_of_isScSmooth n3).isOpen_inter_preimage n1 b1
  have h2 : 𝔛.pushPars S b (τ₀, X.center) = (𝔛.pieceSideFam Γf S b V R).pars t₀ := by rw [pushPars_eq, h₀]
  have hO := q1.inter v2
  refine ⟨_, fun z => B (𝔛.pushPars S b z), hO, ⟨⟨n2, by rw [mem_preimage, h2]; exact b2⟩, v3⟩, ?_, fun t ht v η' h y hy => ?_⟩
  · exact ScFibMap.comp_par (Z := X.𝓕.TSp Λ X.N X.hB) hO b1 (IsScSmooth.of_subset (isScDomain_open (X := X.𝓕.TSp Λ X.N X.hB) hO) (fun z hz => hz.1.1) n3) (fun z hz => hz.1.2) b3
  · have h3 := u2 (v1 ht.2) v η' h y hy
    rw [pushPars_eq] at h3
    exact h3

end PieceInput

end SFT.Perturbation
