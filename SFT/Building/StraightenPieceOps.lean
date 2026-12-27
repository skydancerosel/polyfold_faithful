import SFT.Building.StraightenPieceForms
import SFT.Building.StraightenPieceInverse
import SFT.Building.StraightenPieceLiftMap

/-!
# The transport of forms along the maps between a building and a piece, for moving discs

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 13, and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6.

`𝓕` is a family of buildings, `𝓕'` a family of a piece, `z = (τ, p)`, where `τ` is the parameter of the discs, and `θ_b`, `b = ((a, v), τ)`, are the maps of `exists_pieceTheta` from the surface of the piece to that of the building. Forms with support in a compact part of the core are carried from the bundle over `𝓕` to the bundle
over `𝓕'` by `θ_b^*`, and in the opposite direction by the inverse maps. The forms are anti-linear for the structures at the centres, so the tangent maps are composed with the maps `χ_v`, `χ'_{v'}` which belong to `j(v)`, `j'(v')`.

* `moveR`: the linear maps `χ_v ∘ T θ_b ∘ χ'_{v'}⁻¹`; `isTransport_move`: they are data for the transport of forms.
* **`exists_moveOp`**, **`exists_moveOp_symm`**: the operators in both directions, for a family of maps between two surfaces, sc-smooth in `(b, (v, v'))` for both filtrations.
* `BuildingFamily.strF`: the structures `j(v)` of a family of buildings; `eventually_strF`.
* `exists_continuousAt_theta`: the maps `θ` are continuous in `(z, y)`.
* **`exists_pieceFormOps`**: the operators `A(z)`, `B(z)` for a piece are strong bundle maps in `z = (τ, p)`, on one neighbourhood of the centre, which does not depend on the depth.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface EndSystem

/-! ## 1. A family of maps between two surfaces -/

section Move

variable {S S' : NodedSurface} {P V V' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']

/-- The linear maps `χ_v ∘ T θ_b ∘ χ'_{v'}⁻¹`, `q = (b, (v, v'))`. -/
def moveR (κ : V → AlmostComplexStructure E2 S.S) (κ' : V' → AlmostComplexStructure E2 S'.S) (θ : P → S'.S → S.S) (q : (P × (V × V')) × S'.S) : E2 →L[ℝ] E2 :=
  (shiftJ S.j (κ q.1.2.1) (θ q.1.1 q.2)).comp ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (θ q.1.1) q.2).comp (shiftInv S'.j (κ' q.1.2.2) q.2))

variable {κ : V → AlmostComplexStructure E2 S.S} {κ' : V' → AlmostComplexStructure E2 S'.S} {θ : P → S'.S → S.S} {b₀ : P} {v₀ : V} {v₀' : V'}

/-- **The maps are data for the transport of forms.** -/
theorem isTransport_move {W : EndSystem S} (hκ : ∀ᶠ v in 𝓝 v₀, SmoothJ κ v) (hκ' : ∀ᶠ v in 𝓝 v₀', SmoothJ κ' v ∧ ∀ y, Injective (shiftJ S'.j (κ' v) y)) {x : S'.S}
    (hθ : ∀ᶠ z in 𝓝 (b₀, x), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : P × S'.S => θ q.1 q.2) z) (hi : Immersive (θ b₀) x) (hW : θ b₀ x ∉ W.pts) {μ : S'.S → ℝ} (hμ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ) :
    IsTransport W (fun q : (P × (V × V')) × S'.S => θ q.1.1 q.2) (moveR κ κ' θ) (fun q => μ q.2) (b₀, (v₀, v₀')) x := by
  have t1 : Tendsto (fun q : (P × (V × V')) × S'.S => (q.1.1, q.2)) (𝓝 ((b₀, (v₀, v₀')), x)) (𝓝 (b₀, x)) := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto ((b₀, (v₀, v₀')), x)
  have hG : ∀ᶠ q in 𝓝 (((b₀, (v₀, v₀')) : P × (V × V')), x), ContMDiffAt (𝓘(ℝ, P × (V × V')).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : (P × (V × V')) × S'.S => θ q.1.1 q.2) q := by
    filter_upwards [t1.eventually hθ] with q h1
    have h3 : ContMDiffAt (𝓘(ℝ, P × (V × V')).prod 𝓘(ℝ, E2)) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞ (fun q : (P × (V × V')) × S'.S => (q.1.1, q.2)) q :=
      (ContMDiffAt.comp (I' := 𝓘(ℝ, P × (V × V'))) (g := fun p : P × (V × V') => p.1) q contDiff_fst.contMDiff.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd
    exact ContMDiffAt.comp (g := fun q : P × S'.S => θ q.1 q.2) q h1 h3
  refine ⟨hG, hW, ?_, ?_, Eventually.of_forall fun q => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := μ) q hμ.contMDiffAt contMDiffAt_snd⟩
  · exact smoothTangent_change (S := S) (S' := S') (P := P × (V × V')) (κ := κ) (κ' := κ') (τ := fun q => q.2.1) (τ' := fun q => q.2.2) (contDiff_fst.comp contDiff_snd)
      (contDiff_snd.comp contDiff_snd) (q₀ := (b₀, (v₀, v₀'))) hκ (hκ'.mono fun _ h => h.1) (hκ'.mono fun _ h => h.2) hG
  · obtain ⟨T, h2, h3⟩ := hi
    change Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (θ b₀) x)
    rw [h2.mfderiv]; exact h3

variable {W : EndSystem S} {W' : EndSystem S'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F}

/-- **The operators on forms along `θ`.** The support of `μ` lies in a closed set `K` in the interior of `C`. For `q = (b, (v, v'))` in an open set `N` there are operators `A(q)`, sc-smooth in `q` on both filtrations, with
`(A(q) η)(y) = μ(y) η(θ_b(y)) ∘ χ_v T_yθ_b χ'_{v'}⁻¹`. -/
theorem exists_moveOp (hJ : ∀ v, J₀ (J₀ v) = -v) (hκ : ∀ᶠ v in 𝓝 v₀, SmoothJ κ v) (hκ' : ∀ᶠ v in 𝓝 v₀', SmoothJ κ' v ∧ ∀ y, Injective (shiftJ S'.j (κ' v) y)) {C K : Set S'.S}
    (hθ : ∀ᶠ b in 𝓝 b₀, ∀ p ∈ C, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : P × S'.S => θ q.1 q.2) (b, p)) (hK : IsClosed K) (hKC : K ⊆ interior C) (hi : ∀ p ∈ K, Immersive (θ b₀) p)
    (hK' : ∀ p ∈ K, p ∉ W'.pts ∧ θ b₀ p ∉ W.pts) {μ : S'.S → ℝ} (hμ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ) (hμK : ∀ y ∉ K, μ y = 0) :
    ∃ (N : Set (P × (V × V'))) (A : P × (V × V') → (W.cform hJ 2 le_rfl) 0 →L[ℝ] (W'.cform hJ 2 le_rfl) 0),
      IsOpen N ∧ (b₀, (v₀, v₀')) ∈ N ∧ ScFibMap (E := ScBanach.const (P × (V × V'))) (F := W.cform hJ 2 le_rfl) (F' := W'.cform hJ 2 le_rfl) N A ∧
      ∀ q ∈ N, ∀ η η', coreRel (X := S) (X' := S') J₀ id (fun q : (P × (V × V')) × S'.S => θ q.1.1 q.2) (moveR κ κ' θ) μ q (evLin hJ W 2 le_rfl 0 η) η' → evLin hJ W' 2 le_rfl 0 (A q η) = η' := by
  obtain ⟨N, A, h1, h2, h3, h4⟩ := exists_coreOp (X := S) (X' := S') (W := W) (W' := W') (θ := id) (t₀ := ((b₀, (v₀, v₀')) : P × (V × V'))) hJ continuousAt_id (G := fun q : (P × (V × V')) × S'.S => θ q.1.1 q.2) (R := moveR κ κ' θ)
    hK hμK (fun y hy => (hK' y hy).1) fun p hp => isTransport_move hκ hκ' (by
      rw [nhds_prod_eq]
      exact eventually_prod_iff.2 ⟨_, hθ, _, mem_interior_iff_mem_nhds.1 (hKC hp), fun hw p' hp' => hw p' hp'⟩) (hi p hp) (hK' p hp).2 hμ
  obtain ⟨N', n1, n2, n3⟩ := _root_.mem_nhds_iff.1 (h4.and (h1.mem_nhds h2))
  exact ⟨N', A, n2, n3, h3.mono (relOpen_const h1) (relOpen_const n2) fun q hq => (n1 hq).2, fun q hq => (n1 hq).1⟩

/-- **The operators in the opposite direction.** `g` is the family of the inverse maps of `θ` on the compact set `C` (`exists_compact_inverse`). The support of `μ` lies in a closed set `K` in the image of the interior of `C`. -/
theorem exists_moveOp_symm (hJ : ∀ v, J₀ (J₀ v) = -v) (hκ : ∀ᶠ v in 𝓝 v₀, SmoothJ κ v ∧ ∀ y, Injective (shiftJ S.j (κ v) y)) (hκ' : ∀ᶠ v in 𝓝 v₀', SmoothJ κ' v) {C : Set S'.S} {g : P → S.S → S'.S}
    (hθ : ∀ p ∈ C, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : P × S'.S => θ q.1 q.2) (b₀, p)) (hg₀ : ∀ p ∈ C, g b₀ (θ b₀ p) = p)
    (hg : ∀ p ∈ interior C, ∀ᶠ z in 𝓝 (b₀, θ b₀ p), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : P × S.S => g q.1 q.2) z ∧ θ z.1 (g z.1 z.2) = z.2)
    {K : Set S.S} (hK : IsClosed K) (hKC : K ⊆ θ b₀ '' interior C) (hK' : ∀ p ∈ C, θ b₀ p ∈ K → p ∉ W'.pts ∧ θ b₀ p ∉ W.pts) {μ : S.S → ℝ} (hμ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ) (hμK : ∀ y ∉ K, μ y = 0) :
    ∃ (N : Set (P × (V' × V))) (A : P × (V' × V) → (W'.cform hJ 2 le_rfl) 0 →L[ℝ] (W.cform hJ 2 le_rfl) 0),
      IsOpen N ∧ (b₀, (v₀', v₀)) ∈ N ∧ ScFibMap (E := ScBanach.const (P × (V' × V))) (F := W'.cform hJ 2 le_rfl) (F' := W.cform hJ 2 le_rfl) N A ∧
      ∀ q ∈ N, ∀ η η', coreRel (X := S') (X' := S) J₀ id (fun q : (P × (V' × V)) × S.S => g q.1.1 q.2) (moveR κ' κ g) μ q (evLin hJ W' 2 le_rfl 0 η) η' → evLin hJ W 2 le_rfl 0 (A q η) = η' := by
  obtain ⟨N, A, h1, h2, h3, h4⟩ := exists_coreOp (X := S') (X' := S) (W := W') (W' := W) (θ := id) (t₀ := ((b₀, (v₀', v₀)) : P × (V' × V))) hJ continuousAt_id (G := fun q : (P × (V' × V)) × S.S => g q.1.1 q.2) (R := moveR κ' κ g)
    hK hμK (fun y hy => by obtain ⟨p, hp, rfl⟩ := hKC hy; exact (hK' p (interior_subset hp) hy).2) fun y hy => by
      obtain ⟨p, hp, rfl⟩ := hKC hy
      have hp' := interior_subset hp
      have k1 : ∀ᶠ z in 𝓝 (b₀, θ b₀ p), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : P × S.S => g q.1 q.2) z := (hg p hp).mono fun _ h => h.1
      have c1 : Tendsto (fun z : S.S => (b₀, z)) (𝓝 (θ b₀ p)) (𝓝 (b₀, θ b₀ p)) := (Continuous.prodMk_right b₀).tendsto _
      refine isTransport_move hκ' hκ k1 ?_ (by rw [hg₀ p hp']; exact (hK' p hp' hy).1) hμ
      refine Immersive.of_comp (χ := θ b₀) ?_ ?_ ?_
      · exact (ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := fun q : P × S.S => g q.1 q.2) (f := fun z : S.S => (b₀, z)) _ k1.self_of_nhds (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
      · rw [hg₀ p hp']
        exact (ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := fun q : P × S'.S => θ q.1 q.2) (f := fun z : S'.S => (b₀, z)) _ (hθ p hp') (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
      · exact immersive_id.congr ((c1.eventually (hg p hp)).mono fun z hz => hz.2)
  obtain ⟨N', n1, n2, n3⟩ := _root_.mem_nhds_iff.1 (h4.and (h1.mem_nhds h2))
  exact ⟨N', A, n2, n3, h3.mono (relOpen_const h1) (relOpen_const n2) fun q hq => (n1 hq).2, fun q hq => (n1 hq).1⟩

end Move

/-! ## 2. The structures of a family -/

open BuildingDisks BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}

/-- The structure `j(v)` of the surface before gluing. -/
def BuildingFamily.strF (𝓕 : BuildingFamily B P F₀) (v : 𝓕.DefPar) : AlmostComplexStructure E2 (NodedSurface.sigma Y).S := (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (v c)).j

/-- **The structures `j(v)` are smooth in `v`, and `χ_v` is injective**, for `v` near `0`. -/
theorem BuildingFamily.eventually_strF (𝓕 : BuildingFamily B P F₀) : ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), SmoothJ 𝓕.strF v ∧ ∀ y, Injective (shiftJ (NodedSurface.sigma Y).j (𝓕.strF v) y) := by
  have h1 : ∀ c, ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), v c ∈ (𝓕.S.G c).𝔡.V ∧ PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (v c)) := fun c =>
    ((continuous_apply c).tendsto (0 : 𝓕.DefPar)).eventually (Filter.Eventually.and ((𝓕.S.G c).𝔡.isOpen_V.mem_nhds (𝓕.S.G c).𝔡.zero_mem)
      (eventually_preservesOrientation (X := Y c) ((𝓕.S.G c).𝔡.smooth 0 (𝓕.S.G c).𝔡.zero_mem) (𝓕.S.G c).𝔡.j_zero))
  filter_upwards [eventually_all.2 h1] with v hv
  refine ⟨smoothFamilyAt_sigma (A := fun c (v : 𝓕.DefPar) => ((𝓕.S.G c).𝔡.j (v c)).J) fun c y => ?_, fun y => shiftJ_injective_of_orient (X := Y y.1) (hv y.1).2 y.2⟩
  have h4 : ContMDiffAt (𝓘(ℝ, 𝓕.DefPar).prod 𝓘(ℝ, E2)) (𝓘(ℝ, (𝓕.S.G c).𝔡.E).prod 𝓘(ℝ, E2)) ∞ (fun z : 𝓕.DefPar × (Y c).S => (z.1 c, z.2)) (v, y) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (𝓕.S.G c).𝔡.E) c).contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
  exact ContMDiffAt.comp (v, y) ((𝓕.S.G c).𝔡.smooth (v c) (hv c).1 y) h4

/-! ## 3. The parameters of the operators -/

variable {𝓕 : BuildingFamily B P F₀} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C' : BuildingData H (NodedSurface.sigma Y')} {P' F₀' : Set (NodedSurface.sigma Y').S} {𝓕' : BuildingFamily C' P' F₀'} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}
  (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) (lam : 𝓕.DefPar →L[ℝ] 𝓕'.DefPar)

/-- The parameters of the maps `θ`. -/
abbrev BPar (𝓕 : BuildingFamily B P F₀) (Λ : Type) : Type := (∀ c, (𝓕.S.G c).Param) × Λ

/-- **The parameters** `(((a, v), τ), (v, v'))` at `z = (τ, p)`, where `v' = v'(z)` is the parameter of the member of `𝓕'`. -/
def opPar (z : Λ × (𝓕.PSp N hB) 0) : BPar 𝓕 Λ × (𝓕.DefPar × 𝓕'.DefPar) := ((𝓕.famPar z.2, z.1), (z.2.2, pieceDef S lam z))

theorem opPar_center (v₀ : (ZSp δ hB N) 0) : opPar S lam (τ₀, 𝓕.pZero N hB v₀) = ((0, τ₀), (0, 0)) :=
  Prod.ext (Prod.ext (funext fun c => 𝓕.famPar_zero v₀ c) rfl) (Prod.ext rfl (pieceDef_center S lam v₀))

/-- They are sc-smooth near the centre. -/
theorem exists_isScSmooth_opPar (v₀ : (ZSp δ hB N) 0) : ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧
    IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (BPar 𝓕 Λ × (𝓕.DefPar × 𝓕'.DefPar))) O (opPar S lam) := by
  obtain ⟨O₁, a1, a2, -, a4⟩ := exists_isScSmooth_pieceDef S lam v₀ (W₀ := fun _ => univ) fun _ => univ_mem
  obtain ⟨O₂, b1, b2, b3⟩ := _root_.mem_nhds_iff.1 ((continuous_fst.comp continuous_snd).tendsto ((τ₀, 𝓕.pZero N hB v₀) : Λ × (𝓕.PSp N hB) 0) |>.eventually (center_glueReg (𝓕 := 𝓕) (hB := hB) v₀).eventually)
  have hO := a1.inter b2
  have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hO
  have h1 : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const Λ) (O₁ ∩ O₂) fun z => z.1 := (ScBanach.fstOp (ScBanach.const Λ) (𝓕.PSp N hB)).isScSmooth hd
  have h2 : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := 𝓕.PSp N hB) (O₁ ∩ O₂) fun z => z.2 := (ScBanach.prodSndOp (ScBanach.const Λ) (𝓕.PSp N hB)).isScSmooth hd
  have h4 : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const 𝓕.DefPar) (O₁ ∩ O₂) fun z => z.2.2 :=
    IsScSmooth.comp hd (isScDomain_univ _) ((ScBanach.prodSndOp (GSp δ hB N) (ScBanach.const 𝓕.DefPar)).isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _)
  have h5 : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (∀ c, (𝓕.S.G c).Param)) (O₁ ∩ O₂) fun z => 𝓕.famPar z.2 :=
    isScSmooth_piDep_const (V := fun c => (𝓕.S.G c).Param) hd fun c =>
      isScSmooth_contDiff_comp (P := Λ × (𝓕.T.F c).Param) hd (isScSmooth_splitPar (Λ := Λ) (c := c) hO fun z hz => b1 hz.2) (g := fun y => y.2) contDiff_snd
  exact ⟨_, hO, ⟨a2, b3⟩, isScSmooth_pair_const hd (isScSmooth_pair_const hd h5 h1) (isScSmooth_pair_const hd h4 (IsScSmooth.of_subset hd inter_subset_left a4))⟩

/-- **The maps `θ` are continuous in `(z, y)`**, over a neighbourhood of the centre, on the compact set on which they are defined. -/
theorem exists_continuousAt_theta (v₀ : (ZSp δ hB N) 0) {K₁ : Set (NodedSurface.sigma Y').S} {θ : BPar 𝓕 Λ → (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {V : Set (BPar 𝓕 Λ)} (hV : IsOpen V) (hV₀ : (0, τ₀) ∈ V)
    (hθ : ∀ b ∈ V, ∀ y ∈ K₁, ContMDiffAt (𝓘(ℝ, BPar 𝓕 Λ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : BPar 𝓕 Λ × (NodedSurface.sigma Y').S => θ q.1 q.2) (b, y)) :
    ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ (∀ z ∈ O, ((𝓕.famPar z.2, z.1) : BPar 𝓕 Λ) ∈ V) ∧
      ∀ z ∈ O, ∀ y ∈ K₁, ContinuousAt (fun q : (Λ × (𝓕.PSp N hB) 0) × (NodedSurface.sigma Y').S => θ (𝓕.famPar q.1.2, q.1.1) q.2) (z, y) := by
  obtain ⟨O₀, b1, o1, o2⟩ := _root_.mem_nhds_iff.1 ((continuous_fst.comp continuous_snd).tendsto ((τ₀, 𝓕.pZero N hB v₀) : Λ × (𝓕.PSp N hB) 0) |>.eventually (center_glueReg (𝓕 := 𝓕) (hB := hB) v₀).eventually)
  have o3 : ∀ z ∈ O₀, ContinuousAt (fun z : Λ × (𝓕.PSp N hB) 0 => ((𝓕.famPar z.2, z.1) : BPar 𝓕 Λ)) z := fun z hz =>
    (tendsto_pi_nhds.2 fun c => (𝓕.continuousAt_famPar (b1 hz).mem c).tendsto.comp (continuous_snd.tendsto z)).prodMk_nhds (continuous_fst.tendsto z)
  have o4 : ContinuousOn (fun z : Λ × (𝓕.PSp N hB) 0 => ((𝓕.famPar z.2, z.1) : BPar 𝓕 Λ)) O₀ := fun z hz => (o3 z hz).continuousWithinAt
  have h0 : ((𝓕.famPar (𝓕.pZero N hB v₀), τ₀) : BPar 𝓕 Λ) = (0, τ₀) := Prod.ext (funext fun c => 𝓕.famPar_zero v₀ c) rfl
  refine ⟨_, o4.isOpen_inter_preimage o1 hV, ⟨o2, by rw [mem_preimage, h0]; exact hV₀⟩, fun z hz => hz.2, fun z hz y hy => ?_⟩
  have h2 : ContinuousAt (fun z : Λ × (𝓕.PSp N hB) 0 => ((𝓕.famPar z.2, z.1) : BPar 𝓕 Λ)) z := o3 z hz.1
  exact ContinuousAt.comp (g := fun q : BPar 𝓕 Λ × (NodedSurface.sigma Y').S => θ q.1 q.2) (f := fun q : (Λ × (𝓕.PSp N hB) 0) × (NodedSurface.sigma Y').S => ((𝓕.famPar q.1.2, q.1.1), q.2)) (x := (z, y)) (hθ _ hz.2 y hy).continuousAt
    ((ContinuousAt.comp (f := Prod.fst) (x := (z, y)) h2 continuousAt_fst).prodMk continuousAt_snd)

/-! ## 4. The operators of a piece -/

/-- Families of operators with finitely many parameters, composed with an sc-smooth map. -/
theorem ScFibMap.comp_par {Z F F' : ScBanach} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {O : Set (Z 0)} (hO : IsOpen O) {N : Set V} (hN : IsOpen N) {f : Z 0 → V}
    (hf : IsScSmooth (E := Z) (F := ScBanach.const V) O f) (hm : MapsTo f O N) {A : V → F 0 →L[ℝ] F' 0} (hA : ScFibMap (E := ScBanach.const V) N A) : ScFibMap (E := Z) O fun z => A (f z) := by
  have h1 : IsRelOpenInQuadrant Z univ O := ⟨isPartialQuadrant_univ _, O, hO, (inter_univ _).symm⟩
  exact ScFibMap.comp h1 (relOpen_const hN) hf hm hA (ScFibMap.const h1 (ScOperator.id F))

/-- **The transport of forms between the building and a piece is a strong bundle map in `z = (τ, p)`.** `θ` is a map as in `exists_pieceTheta`, on the compact set `K₁`; the compact set `K₂` lies in the interior of `K₁`. There are maps `g_b` which are inverse to `θ_b` on `K₂`; for every `μ` with support in the interior of `K₁`, and every `μ` with support in the image of the interior of `K₂`, there are
a neighbourhood of the centre and operators over it, sc-smooth in `z` for both filtrations:

* `(A(z) η)(y) = μ(y) η(θ_b(y)) ∘ χ_v T_yθ_b χ'_{v'}⁻¹`, from the forms on the building to the forms on the piece;
* `(A'(z) η')(x) = μ(x) η'(g_b(x)) ∘ χ'_{v'} T_xg_b χ_v⁻¹`, from the forms on the piece to the forms on the building,

where `b = ((a, v), τ)` and `v' = v'(z)` belong to `z`. -/
theorem exists_pieceFormOps [T2Space Q] [Nonempty (NodedSurface.sigma Y').S] (hC : C'.IsBuilding 3 (δ.δ 0).δ) (hR : C'.IsRestr B e) (v₀ : (ZSp δ hB N) 0) {K₁ : Set (NodedSurface.sigma Y').S} (hKn : ∀ q ∈ K₁, q ∉ C'.punct ∪ (NodedSurface.sigma Y').nodalPts)
    {θ : BPar 𝓕 Λ → (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {V : Set (BPar 𝓕 Λ)} (hV : IsOpen V) (hV₀ : (0, τ₀) ∈ V)
    (hθ : ∀ b ∈ V, ∀ y ∈ K₁, ContMDiffAt (𝓘(ℝ, BPar 𝓕 Λ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : BPar 𝓕 Λ × (NodedSurface.sigma Y').S => θ q.1 q.2) (b, y)) (hθ0 : ∀ y ∈ K₁, θ (0, τ₀) y = e y)
    {K₂ : Set (NodedSurface.sigma Y').S} (hK₂ : IsCompact K₂) (h21 : K₂ ⊆ interior K₁) :
    ∃ g : BPar 𝓕 Λ → (NodedSurface.sigma Y).S → (NodedSurface.sigma Y').S,
      (∀ᶠ b in 𝓝 (0, τ₀), ∀ y ∈ K₂, g b (θ b y) = y) ∧
      (∀ K : Set (NodedSurface.sigma Y).S, IsCompact K → K ⊆ e '' interior K₂ → ∀ᶠ b in 𝓝 (0, τ₀), ∀ x ∈ K, g b x ∈ K₂ ∧ θ b (g b x) = x) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v),
        (∀ (K : Set (NodedSurface.sigma Y').S) (μ : (NodedSurface.sigma Y').S → ℝ), IsClosed K → K ⊆ interior K₁ → ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ → (∀ y ∉ K, μ y = 0) →
          ∃ (O : Set (Λ × (𝓕.PSp N hB) 0)) (A : Λ × (𝓕.PSp N hB) 0 → ((endSystem δ hB).cform hJ 2 le_rfl) 0 →L[ℝ] ((endSystem δ hC).cform hJ 2 le_rfl) 0),
            IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ ScFibMap (E := 𝓕.TSp Λ N hB) (F := (endSystem δ hB).cform hJ 2 le_rfl) (F' := (endSystem δ hC).cform hJ 2 le_rfl) O A ∧
            ∀ z ∈ O, ∀ η η', coreRel (X := NodedSurface.sigma Y) (X' := NodedSurface.sigma Y') J₀ id (fun q : (BPar 𝓕 Λ × (𝓕.DefPar × 𝓕'.DefPar)) × (NodedSurface.sigma Y').S => θ q.1.1 q.2) (moveR 𝓕.strF 𝓕'.strF θ) μ (opPar S lam z)
              (evLin hJ (endSystem δ hB) 2 le_rfl 0 η) η' → evLin hJ (endSystem δ hC) 2 le_rfl 0 (A z η) = η') ∧
        ∀ (K : Set (NodedSurface.sigma Y).S) (μ : (NodedSurface.sigma Y).S → ℝ), IsClosed K → K ⊆ e '' interior K₂ → ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ → (∀ x ∉ K, μ x = 0) →
          ∃ (O : Set (Λ × (𝓕.PSp N hB) 0)) (A : Λ × (𝓕.PSp N hB) 0 → ((endSystem δ hC).cform hJ 2 le_rfl) 0 →L[ℝ] ((endSystem δ hB).cform hJ 2 le_rfl) 0),
            IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ ScFibMap (E := 𝓕.TSp Λ N hB) (F := (endSystem δ hC).cform hJ 2 le_rfl) (F' := (endSystem δ hB).cform hJ 2 le_rfl) O A ∧
            ∀ z ∈ O, ∀ η η', coreRel (X := NodedSurface.sigma Y') (X' := NodedSurface.sigma Y) J₀ id (fun q : (BPar 𝓕 Λ × (𝓕'.DefPar × 𝓕.DefPar)) × (NodedSurface.sigma Y).S => g q.1.1 q.2) (moveR 𝓕'.strF 𝓕.strF g) μ
              ((opPar S lam z).1, ((opPar S lam z).2.2, (opPar S lam z).2.1)) (evLin hJ (endSystem δ hC) 2 le_rfl 0 η) η' → evLin hJ (endSystem δ hB) 2 le_rfl 0 (A z η) = η' := by
  have hθ' : ∀ᶠ b in 𝓝 ((0, τ₀) : BPar 𝓕 Λ), ∀ p ∈ K₁, ContMDiffAt (𝓘(ℝ, BPar 𝓕 Λ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : BPar 𝓕 Λ × (NodedSurface.sigma Y').S => θ q.1 q.2) (b, p) := by
    filter_upwards [hV.mem_nhds hV₀] with b hb using hθ b hb
  have hEi : ∀ p ∈ interior K₁, Immersive (θ (0, τ₀)) p := fun p hp => by
    refine Immersive.congr (θ := e) ⟨_, (hR.emb.mdiff p).hasMFDerivAt, hR.emb.tm_injective p⟩ ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 hp] with q hq using hθ0 q hq
  have h21' : K₂ ⊆ K₁ := h21.trans interior_subset
  have him : e '' interior K₂ = θ (0, τ₀) '' interior K₂ := image_congr fun y hy => (hθ0 y (h21' (interior_subset hy))).symm
  have hpY' : ∀ p ∈ K₁, p ∉ (endSystem δ hC).pts := fun p hp h => hKn p hp ((mem_pts_iff hC).1 h)
  have hpY : ∀ p ∈ K₁, θ (0, τ₀) p ∉ (endSystem δ hB).pts := fun p hp h => by
    rw [hθ0 p hp] at h
    exact hKn p hp (hR.of_mem_ends hB ((mem_pts_iff hB).1 h))
  have hstr : ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), SmoothJ 𝓕.strF v := 𝓕.eventually_strF.mono fun _ h => h.1
  have hstr' : ∀ᶠ v in 𝓝 (0 : 𝓕'.DefPar), SmoothJ 𝓕'.strF v := 𝓕'.eventually_strF.mono fun _ h => h.1
  obtain ⟨O₀, o1, o2, o3⟩ := exists_isScSmooth_opPar S lam v₀
  have o4 := continuousOn_of_isScSmooth o3
  have hc := opPar_center S lam v₀
  -- the inverse maps
  obtain ⟨g, g1, g2⟩ := exists_compact_inverse (θ := fun q : BPar 𝓕 Λ × (NodedSurface.sigma Y').S => θ q.1 q.2) hK₂ (hθ'.mono fun b hb p hp => hb p (h21' hp)) (fun p hp => hEi p (h21 hp))
    fun p hp p' hp' h => hR.emb.emb.injective ((hθ0 p (h21' hp)).symm.trans (h.trans (hθ0 p' (h21' hp'))))
  refine ⟨fun b x => g (b, x), g1, fun K hK hK2 => ?_, fun hJ => ⟨fun K μ hK hKK hμ hμK => ?_, fun K μ hK hKK hμ hμK => ?_⟩⟩
  · refine hK.eventually_forall_of_forall_eventually (P := fun b x => g (b, x) ∈ K₂ ∧ θ b (g (b, x)) = x) fun x hx => ?_
    rw [him] at hK2
    obtain ⟨p, hp, rfl⟩ := hK2 hx
    exact (g2 p hp).mono fun _ h => h.2
  · obtain ⟨N₁, A, n1, n2, n3, n4⟩ := exists_moveOp (W := endSystem δ hB) (W' := endSystem δ hC) hJ hstr 𝓕'.eventually_strF hθ' hK hKK (fun p hp => hEi p (hKK hp)) (fun p hp => ⟨hpY' p (interior_subset (hKK hp)), hpY p (interior_subset (hKK hp))⟩) hμ hμK
    have hO : IsOpen (O₀ ∩ opPar S lam ⁻¹' N₁) := o4.isOpen_inter_preimage o1 n1
    refine ⟨_, fun z => A (opPar S lam z), hO, ⟨o2, by rw [mem_preimage, hc]; exact n2⟩, ?_, fun z hz => n4 _ hz.2⟩
    exact ScFibMap.comp_par hO n1 (IsScSmooth.of_subset (isScDomain_open (X := 𝓕.TSp Λ N hB) hO) inter_subset_left o3) (fun z hz => hz.2) n3
  · rw [him] at hKK
    obtain ⟨N₁, A, n1, n2, n3, n4⟩ := exists_moveOp_symm (W := endSystem δ hB) (W' := endSystem δ hC) (g := fun b x => g (b, x)) hJ 𝓕.eventually_strF hstr' (fun p hp => hθ'.self_of_nhds p (h21' hp)) (fun p hp => g1.self_of_nhds p hp)
      (fun p hp => (g2 p hp).mono fun _ h => ⟨h.1, h.2.2⟩) hK hKK (fun p hp _ => ⟨hpY' p (h21' hp), hpY p (h21' hp)⟩) hμ hμK
    let sw : BPar 𝓕 Λ × (𝓕.DefPar × 𝓕'.DefPar) → BPar 𝓕 Λ × (𝓕'.DefPar × 𝓕.DefPar) := fun q => (q.1, (q.2.2, q.2.1))
    have hsw : ContDiff ℝ ∞ sw := by fun_prop
    have hO : IsOpen (O₀ ∩ opPar S lam ⁻¹' (sw ⁻¹' N₁)) := o4.isOpen_inter_preimage o1 (n1.preimage hsw.continuous)
    have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hO
    refine ⟨_, fun z => A (sw (opPar S lam z)), hO, ⟨o2, by rw [mem_preimage, hc]; exact n2⟩, ?_, fun z hz => n4 _ hz.2⟩
    exact ScFibMap.comp_par hO n1 (isScSmooth_contDiff_comp (P := BPar 𝓕 Λ × (𝓕.DefPar × 𝓕'.DefPar)) hd (IsScSmooth.of_subset hd inter_subset_left o3) (g := sw) hsw) (fun z hz => hz.2) n3

end SFT
