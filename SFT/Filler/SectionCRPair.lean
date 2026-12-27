import SFT.Filler.SectionCRGlue
import SFT.Building.FilledNecksDiff

/-!
# The map on the half-cylinders of a pair and the Cauchy–Riemann part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. The function `neckG` of a pair, in the coordinates `ℝ × ℝ^d`, is the cylinder of the data plus the
(glued) functions of the reading; hence the pair `crPartH` has the values `±½ (∂_s G + J ∂_t G)`.

* `halfG`: the functions `q + f` on the two half-cylinders for `a = 0`, and `q + ⊕_a(f)` in the two coordinates for `a ≠ 0`.
* **`crPartH_values`**: the values of `crPartH` on a pair in the splicing core.
* `crElX_pjE`, `crElX_fixed`, `crElX_far`: `crElX` depends only on the projection of the element, and it is in the fibre.
* `crElX`, **`crElH`**, **`crElX_values`**: the same for the pairs of a building, for the function `neckX` of an element `x` of the splicing core; `neckG` is `neckX` for the reading.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Module Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck Metric
open SFT.Fredholm (Ambient OrbitChart k_ne_zero isHol_dataAt matching_dataAt)
open SFT.Orbit (vecE CRData dbarAt)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

/-! ## 1. One neck -/

section Two

variable {P ι X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] [Fintype X] [DecidableEq X] {N : NeckData P (Option ι) X} {Dx Dy : CRData P ι} {ℓ : ℕ} {hℓ : 2 ≤ ℓ}
  {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- The map on the half-cylinder `b` (`b = false`: the lower one) with the functions `f` of a pair. -/
def halfG (Dx Dy : CRData P ι) (β : ℝ → ℝ) (T c c' : ℝ) (v : P) (a : ℂ) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι) (b : Bool) (z : ℝ × ℝ) : SFT.Orbit.Tgt ι :=
  open Classical in if a = 0 then (if b then (Dy.cylMap T c' v + fun z => f false (-z)) (-z) else (Dx.cylMap T c v + f true) z)
  else if b then (Dx.cylMap T c v + gluFn β a f) (glLength a - z.1, glTwist a - z.2) else (Dx.cylMap T c v + gluFn β a f) z

lemma contDiff_gluFn (hβ : IsCutoff β) (a : ℂ) {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : ∀ b, ContDiff ℝ 1 (f b)) : ContDiff ℝ 1 (gluFn β a f) := by
  have h1 : ContDiff ℝ 1 fun y : ℝ × ℝ => β (y.1 - glLength a / 2) := (hβ.smooth.of_le (by exact_mod_cast le_top)).comp (contDiff_fst.sub contDiff_const)
  exact (h1.smul (hf true)).add ((contDiff_const.sub h1).smul ((hf false).comp ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd))))

lemma halfG_eqs (T c c' : ℝ) (v : P) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι) : halfG Dx Dy β T c c' v 0 f false = Dx.cylMap T c v + f true ∧
    halfG Dx Dy β T c c' v 0 f true = (fun z => (Dy.cylMap T c' v + fun z => f false (-z)) (0 - z)) ∧ ∀ a : ℂ, a ≠ 0 → halfG Dx Dy β T c c' v a f false = Dx.cylMap T c v + gluFn β a f ∧
      halfG Dx Dy β T c c' v a f true = fun z => (Dx.cylMap T c v + gluFn β a f) ((glLength a, glTwist a) - z) :=
  ⟨funext fun z => by simp [halfG], funext fun z => by simp [halfG], fun a h => ⟨funext fun z => by simp [halfG, h], funext fun z => by simp only [halfG, h, if_false, if_true]; rfl⟩⟩

lemma contDiff_halfG (hβ : IsCutoff β) (T c c' : ℝ) (v : P) (a : ℂ) {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : ∀ b, ContDiff ℝ 1 (f b)) (b : Bool) : ContDiff ℝ 1 (halfG Dx Dy β T c c' v a f b) := by
  have h1 : ContDiff ℝ 1 (Dx.cylMap T c v + gluFn β a f) := (contDiff_cylMap Dx T c v).add (contDiff_gluFn hβ a hf)
  obtain ⟨e1, e2, e3⟩ := halfG_eqs (Dx := Dx) (Dy := Dy) (β := β) T c c' v f
  by_cases h : a = 0
  · subst h
    cases b
    · rw [e1]; exact (contDiff_cylMap Dx T c v).add (hf true)
    · rw [e2]
      exact ((contDiff_cylMap Dy T c' v).add ((hf false).comp contDiff_neg)).comp (contDiff_const.sub contDiff_id)
  · obtain ⟨e4, e5⟩ := e3 a h
    cases b
    · rw [e4]; exact h1
    · rw [e5]; exact h1.comp (contDiff_const.sub contDiff_id)

/-- **The values of `crPartH` on the splicing core.** -/
theorem crPartH_values {v : P} (ha' : ‖N.a v‖ < 1 / 4) {T : ℝ} (hx : Dx.IsHol T v) (hy : Dy.IsHol T v) (hJ : ∀ z, Dx.J (v, z) = Dy.J (v, z)) (hm : N.a v ≠ 0 → SFT.Orbit.Matching Dx Dy v (glTwist (N.a v))) (c c' : ℝ)
    {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hP : N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v 0 k = k) {hk : 2 ≤ ℓ + 1 + 0} {hk' : 2 ≤ ℓ + 0}
    {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep hk k f) (hg : IsRep hk' (crPartH N Dx Dy hℓ δ h0 hmono hβ 0 v k) g) (b : Bool) {z : ℝ × ℝ} (hz : 0 < z.1) (hz' : N.a v ≠ 0 → z.1 < glLength (N.a v)) :
    g (!b) z = (if N.a v = 0 then 1 else β (z.1 - glLength (N.a v) / 2 - 2)) • sideSgn (!b) • dbarAt (fun x => Dx.J (v, x)) (halfG Dx Dy β T c c' v (N.a v) f b) z := by
  rw [crPartH, hP] at hg
  obtain ⟨e1, e2, e3⟩ := halfG_eqs (Dx := Dx) (Dy := Dy) (β := β) T c c' v f
  by_cases h : N.a v = 0
  · rw [h, SFT.gluCut_zero (ℓ := ℓ), SFT.gluCut_zero (ℓ := ℓ + 1)] at hg
    obtain ⟨h1, h2⟩ := crPair_values hℓ h0 hx hy c c' hf hg hz
    rw [if_pos h, one_smul, h]
    cases b
    · rw [e1]; exact h1.trans (one_smul ℝ _).symm
    · rw [e2, dbarAt_neg, funext hJ, zero_sub]
      exact h2.trans ((neg_one_smul ℝ _).trans (neg_neg _)).symm
  · obtain ⟨h1, h2⟩ := crNeck_values hβ hℓ h0 h ha' hx (hm h) c hf hg z.2 hz (hz' h)
    obtain ⟨e4, e5⟩ := e3 _ h
    rw [if_neg h]
    cases b
    · rw [e4]; exact h1.trans (congrArg _ (one_smul ℝ _).symm)
    · rw [e5, dbarAt_neg]
      exact h2.trans (congrArg _ ((neg_one_smul ℝ _).trans (neg_neg _)).symm)

end Two

/-! ## 2. The pairs of a building -/

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h} (𝒵 : ∀ z, IfaceChart C z) (𝒩 : ∀ e, NodeChart C e)

/-- The gluing parameter of an element at the pair `j`. -/
abbrev aX (C : SecCoord X 𝒜 h) (ρ : Fin X.B.top → ℝ) (α : FloorNode X.B → ℂ) (j : Pr X.B) (x : El C.Λ (toRN (finrank ℝ E)) j) : ℂ := glE C.Λ (toRN (finrank ℝ E)) ρ α j x

open Classical in
/-- **The glued map of the element `x` at the pair `j`**, in the coordinates of the half-cylinder `b`; `neckG` is this map for the reading. -/
def neckX (C : SecCoord X 𝒜 h) (ρ : Fin X.B.top → ℝ) (α : FloorNode X.B → ℂ) (j : Pr X.B) (b : Bool) (x : El C.Λ (toRN (finrank ℝ E)) j) (z : ℝ × ℝ) : Tgt (finrank ℝ E) :=
  if aX C ρ α j x = 0 then hlf C.Λ (toRN (finrank ℝ E)) j b x z
  else if b then nkE C.Λ (toRN (finrank ℝ E)) ρ α X.β j x (glLength (aX C ρ α j x) - z.1, glTwist (aX C ρ α j x) - z.2)
  else nkE C.Λ (toRN (finrank ℝ E)) ρ α X.β j x z

lemma neckG_eq_neckX (p : (KSrc X 𝒜 h) 0) (j : Pr X.B) (b : Bool) (z : ℝ × ℝ) : neckG C j b p z = neckX C p.1.1 p.1.2.1 j b (readK C j p) z := rfl

/-- The parameters `(r, P)` at an interface pair. -/
def vI (X : ChartData δ) (ρ : Fin X.B.top → ℝ) (z : IfacePair X.B) (P : Par4) : ℝ × Par4 := (ρ (ifaceIdx X.hB z), P)

/-- **The Cauchy–Riemann part at the pair `j`**, with values in the fibre: `crEl` with the projection of the fibres (`gluCut`) as the last factor; for an element `x`. -/
def crElX (ρ : Fin X.B.top → ℝ) (α : FloorNode X.B → ℂ) : ∀ (j : Pr X.B), El C.Λ (toRN (finrank ℝ E)) j → (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) 0
  | .inl z, x => crPartH ((𝒵 z).nk 0) ((𝒵 z).c.dataAt (𝒵 z).γ.2 (𝒵 z).hA (𝒵 z).P.1.k (contDiff_phX 0)) ((𝒵 z).c.dataAt (𝒵 z).γ.2 (𝒵 z).hA (𝒵 z).P.1.k (contDiff_phY (𝒵 z).P.1.k 0)) le_rfl
      (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0 (vI X ρ z x.1) (unswapSc (finrank ℝ E) _ _ _ 0 x.2)
  | .inr e, x => crPartH (nodeVarNeck (𝒩 e).hA 0) (nodeVarData (𝒩 e).hA 0) (nodeVarData (𝒩 e).hA 0) le_rfl (δ.wt none) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0 (α e, (toRN (finrank ℝ E)).symm x.1.2)
      (unswapSc (finrank ℝ E) _ _ _ 0 x.2)

/-- The Cauchy–Riemann part for the reading of the parameter `p`. -/
def crElH (j : Pr X.B) (p : (KSrc X 𝒜 h) 0) : (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) 0 := crElX 𝒵 𝒩 p.1.1 p.1.2.1 j (readK C j p)

/-- The extension of `J̃` in the chart of the pair. -/
def chA (α : FloorNode X.B → ℂ) : ∀ (_ : Pr X.B), (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))
  | .inl z => (𝒵 z).A
  | .inr e => fun x => (𝒩 e).A (α e, x)

/-- The coordinates `ℝ × ℝ^d` with the Euclidean norm. -/
def upT (d : ℕ) (x : SFT.Orbit.Tgt (Fin d)) : Tgt d := (x.1, toRN d x.2)

lemma upT_add {d : ℕ} (x y : SFT.Orbit.Tgt (Fin d)) : upT d (x + y) = upT d x + upT d y := Prod.ext rfl (map_add _ _ _)
lemma upT_smul {d : ℕ} (c : ℝ) (y : SFT.Orbit.Tgt (Fin d)) : upT d (c • y) = c • upT d y := Prod.ext rfl (map_smul _ _ _)

lemma upT_halfVal {d : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (w : (orbitSc d δ h0 hmono) 0) (b : Bool) (p : ℝ × ℝ) : upT d (halfVal w b p) = if b then valN w (dnP p) else valP w (upP p) := by
  rw [halfVal, SFT.idProd_apply]
  exact Prod.ext rfl ((toRN d).apply_symm_apply _)

/-- The two cylinders at an interface pair. -/
lemma IfaceChart.cyl {z : IfacePair X.B} (Z : IfaceChart C z) (v : ℝ × Par4) (c : ℝ) (y : ℝ × ℝ) :
    upT _ ((Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phX 0)).cylMap Z.P.1.T c v y) = stdEnd (loopR (kLoop C.Λ (toRN (finrank ℝ E)) z)) (kOrb C.Λ (toRN (finrank ℝ E)) z).T (kOrb C.Λ (toRN (finrank ℝ E)) z).k c v.2.2.2.1 y ∧
      upT _ ((Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phY Z.P.1.k 0)).cylMap Z.P.1.T c v (-y)) =
        stdEnd (loopR (kLoop C.Λ (toRN (finrank ℝ E)) z)) (-(kOrb C.Λ (toRN (finrank ℝ E)) z).T) (-((kOrb C.Λ (toRN (finrank ℝ E)) z).k : ℤ)) c (v.2.2.2.1 + (kOrb C.Λ (toRN (finrank ℝ E)) z).k * v.2.2.2.2) y := by
  have e1 : (kOrb C.Λ (toRN (finrank ℝ E)) z).T = Z.P.1.T := Z.perOf_eq
  have e2 : (kOrb C.Λ (toRN (finrank ℝ E)) z).k = Z.P.1.k := by change covOf X.B z.1.1 = _; rw [covOf, Z.orbit]; rfl
  have e3 : ∀ u : ℝ, toRN (finrank ℝ E) (Z.c.hat u) = loopR (kLoop C.Λ (toRN (finrank ℝ E)) z) u := fun u => by
    change _ = toRN (finrank ℝ E) (C.Λ.ch (.inl z) (X.L.γ z.1.1 (u : S¹)))
    rw [Z.loop, ← C.Λ.ch_eq (.inl z, false)]
    exact congrArg (toRN _) (congrFun Z.chart _).symm
  rw [e1, e2]
  constructor
  · refine Prod.ext rfl ((e3 _).trans (congrArg _ ?_))
    change (Z.P.1.k : ℝ) * y.2 + (0 + v.2).2.2.1 = _
    rw [zero_add]; push_cast; rfl
  · refine Prod.ext (by change Z.P.1.T * -y.1 + c = -Z.P.1.T * y.1 + c; ring) ((e3 _).trans (congrArg _ ?_))
    change (Z.P.1.k : ℝ) * -y.2 + ((0 + v.2).2.2.1 + ((Z.P.1.k : ℤ) : ℝ) * (0 + v.2).2.2.2) = _
    rw [zero_add]; push_cast; ring

variable {ρ : Fin X.B.top → ℝ} {α : FloorNode X.B → ℂ}

/-- The condition on the parameters of an element at the pair `j`: the first part of `dmE`. -/
def DmW (C : SecCoord X 𝒜 h) (ρ : Fin X.B.top → ℝ) (α : FloorNode X.B → ℂ) : ∀ j : Pr X.B, El C.Λ (toRN (finrank ℝ E)) j → Prop
  | .inl z, x => vI X ρ z x.1 ∈ corePar (perOf X.B z.1.1)
  | .inr e, _ => ‖α e‖ < 1 / 4

lemma dmW_of_mem {j : Pr X.B} {x : El C.Λ (toRN (finrank ℝ E)) j} (hx : x ∈ dmE C.Λ (toRN (finrank ℝ E)) ρ α j) : DmW C ρ α j x := by
  rcases j with z | e
  exacts [hx.1, hx]

lemma dmW_pjE {j : Pr X.B} {x : El C.Λ (toRN (finrank ℝ E)) j} (hx : DmW C ρ α j x) : DmW C ρ α j (pjE C ρ α j x) := by
  rcases j with z | e <;> exact hx

lemma IfaceChart.mem_D' {z : IfacePair X.B} (Z : IfaceChart C z) (hρ : ∀ m, 0 ≤ ρ m) {x : El C.Λ (toRN (finrank ℝ E)) (.inl z)} (hx : DmW C ρ α (.inl z) x) :
    vI X ρ z x.1 ∈ (Z.nk 0).D ∩ (Z.nk 0).C := by
  refine ⟨?_, hρ _⟩
  have h1 : vI X ρ z x.1 ∈ corePar (perOf X.B z.1.1) := hx
  rw [Z.perOf_eq] at h1
  change cenPar 0 (vI X ρ z x.1) ∈ corePar Z.P.1.T
  rw [cenPar, zero_add]; exact h1

lemma IfaceChart.a_eq' {z : IfacePair X.B} (Z : IfaceChart C z) (x : El C.Λ (toRN (finrank ℝ E)) (.inl z)) : (Z.nk 0).a (vI X ρ z x.1) = aX C ρ α (.inl z) x := by
  change coreGl Z.P.1.T (cenPar 0 (vI X ρ z x.1)) = coreGl (perOf X.B z.1.1) (vI X ρ z x.1)
  rw [cenPar, zero_add, Z.perOf_eq]

/-- The element at an interface pair is the cylinder plus the functions of the reading. -/
lemma IfaceChart.neckX_eq {z : IfacePair X.B} (Z : IfaceChart C z) (hρ : ∀ m, 0 ≤ ρ m) {x : El C.Λ (toRN (finrank ℝ E)) (.inl z)} (hp : DmW C ρ α (.inl z) x) {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt (Fin (finrank ℝ E))}
    (hf : ∀ b (y : ℝ × ℝ), 0 < y.1 → f (!b) y = halfVal x.2 b y) (b : Bool) {y : ℝ × ℝ} (hy : 0 < y.1)
    (hy' : aX C ρ α (.inl z) x ≠ 0 → y.1 < glLength (aX C ρ α (.inl z) x)) : neckX C ρ α (.inl z) b x y =
      upT _ (halfG (Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phX 0)) (Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phY Z.P.1.k 0)) X.β Z.P.1.T (vI X ρ z x.1).2.1 (vI X ρ z x.1).2.2.1 (vI X ρ z x.1) (aX C ρ α (.inl z) x) f b y) := by
  obtain ⟨e1, e2, e3⟩ := halfG_eqs (Dx := Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phX 0)) (Dy := Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phY Z.P.1.k 0)) (β := X.β) Z.P.1.T (vI X ρ z x.1).2.1 (vI X ρ z x.1).2.2.1 (vI X ρ z x.1) f
  by_cases h0 : aX C ρ α (.inl z) x = 0
  · rw [neckX, if_pos h0, h0]
    cases b
    · rw [e1, Pi.add_apply, upT_add, (Z.cyl _ _ _).1, show f true y = _ from hf false y hy, upT_halfVal]; rfl
    · rw [e2]
      simp only [zero_sub, Pi.add_apply, neg_neg]
      rw [upT_add, (Z.cyl _ _ _).2, show f false y = _ from hf true y hy, upT_halfVal]; rfl
  · obtain ⟨e4, e5⟩ := e3 _ h0
    have key : ∀ y : ℝ × ℝ, 0 < y.1 → y.1 < glLength (aX C ρ α (.inl z) x) → nkE C.Λ (toRN (finrank ℝ E)) ρ α X.β (.inl z) (x) y =
        upT _ (((Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phX 0)).cylMap Z.P.1.T (vI X ρ z x.1).2.1 (vI X ρ z x.1) + gluFn X.β (aX C ρ α (.inl z) x) f) y) := fun y h1 h2 => by
      rw [nkE_iface, ifNeck_eq X.hβ _ _ _ ((hρ _).lt_of_ne' (glE_iface_ne h0)) hp.1, Pi.add_apply, upT_add, (Z.cyl _ _ _).1, gluFn, upT_add, upT_smul, upT_smul,
        show f true y = _ from hf false y h1, show f false _ = _ from hf true _ (sub_pos.2 h2), upT_halfVal, upT_halfVal]
      have e6 : X.β (-(y.1 - glLength (aX C ρ α (.inl z) x) / 2)) = 1 - X.β (y.1 - glLength (aX C ρ α (.inl z) x) / 2) := eq_sub_of_add_eq (X.hβ.symm _)
      rw [← e6]; rfl
    rw [neckX, if_neg h0]
    cases b
    · rw [e4]; exact key y hy (hy' h0)
    · rw [e5]; exact key _ (sub_pos.2 (hy' h0)) (sub_lt_self _ hy)

/-- The element at a node is the constant plus the functions of the reading. -/
lemma NodeChart.neckX_eq {e : FloorNode X.B} (Z : NodeChart C e) {x : El C.Λ (toRN (finrank ℝ E)) (.inr e)} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt (Fin (finrank ℝ E))}
    (hf : ∀ b (y : ℝ × ℝ), 0 < y.1 → f (!b) y = halfVal x.2 b y) (b : Bool) {y : ℝ × ℝ} (hy : 0 < y.1)
    (hy' : aX C ρ α (.inr e) x ≠ 0 → y.1 < glLength (aX C ρ α (.inr e) x)) : neckX C ρ α (.inr e) b x y =
      upT _ (halfG (nodeVarData Z.hA 0) (nodeVarData Z.hA 0) X.β 0 x.1.1 x.1.1 ((α e, (toRN (finrank ℝ E)).symm x.1.2)) (aX C ρ α (.inr e) x) f b y) := by
  have hc : ∀ y, upT _ ((nodeVarData Z.hA 0).cylMap 0 x.1.1 ((α e, (toRN (finrank ℝ E)).symm x.1.2)) y) = x.1 := fun y => by
    refine Prod.ext (by change 0 * y.1 + x.1.1 = x.1.1; ring) ?_
    change toRN _ (0 + (toRN _).symm x.1.2) = x.1.2
    rw [zero_add]; exact (toRN _).apply_symm_apply _
  obtain ⟨e1, e2, e3⟩ := halfG_eqs (Dx := nodeVarData Z.hA 0) (Dy := nodeVarData Z.hA 0) (β := X.β) 0 x.1.1 x.1.1 ((α e, (toRN (finrank ℝ E)).symm x.1.2)) f
  by_cases h0 : aX C ρ α (.inr e) x = 0
  · rw [neckX, if_pos h0, h0]
    cases b
    · rw [e1, Pi.add_apply, upT_add, hc, show f true y = _ from hf false y hy, upT_halfVal]; rfl
    · rw [e2]
      simp only [zero_sub, Pi.add_apply, neg_neg]
      rw [upT_add, hc, show f false y = _ from hf true y hy, upT_halfVal]; rfl
  · obtain ⟨e4, e5⟩ := e3 _ h0
    have key : ∀ y : ℝ × ℝ, 0 < y.1 → y.1 < glLength (aX C ρ α (.inr e) x) → nkE C.Λ (toRN (finrank ℝ E)) ρ α X.β (.inr e) (x) y =
        upT _ (((nodeVarData Z.hA 0).cylMap 0 x.1.1 ((α e, (toRN (finrank ℝ E)).symm x.1.2)) + gluFn X.β (aX C ρ α (.inr e) x) f) y) := fun y h1 h2 => by
      have e6 : X.β (-(y.1 - glLength (aX C ρ α (.inr e) x) / 2)) = 1 - X.β (y.1 - glLength (aX C ρ α (.inr e) x) / 2) := (eq_sub_of_add_eq (X.hβ.symm _))
      rw [nkE_node, nodeZ, Pi.add_apply, upT_add, hc, gluFn, upT_add, upT_smul, upT_smul, show f true y = _ from hf false y h1, show f false _ = _ from hf true _ (sub_pos.2 h2), upT_halfVal, upT_halfVal]
      change X.β (y.1 - glLength (aX C ρ α (.inr e) x) / 2) • (x.1 + valP x.2 (upP y)) + X.β (-(y.1 - glLength (aX C ρ α (.inr e) x) / 2)) • (x.1 + valN x.2 (dnP (glLength (aX C ρ α (.inr e) x) - y.1, glTwist (aX C ρ α (.inr e) x) - y.2))) =
        x.1 + (X.β (y.1 - glLength (aX C ρ α (.inr e) x) / 2) • valP x.2 (upP y) + (1 - X.β (y.1 - glLength (aX C ρ α (.inr e) x) / 2)) • valN x.2 (dnP (glLength (aX C ρ α (.inr e) x) - y.1, glTwist (aX C ρ α (.inr e) x) - y.2)))
      rw [e6]; module
    rw [neckX, if_neg h0]
    cases b
    · rw [e4]; exact key y hy (hy' h0)
    · rw [e5]; exact key _ (sub_pos.2 (hy' h0)) (sub_lt_self _ hy)

/-- **The function `neckX` and the values of `crElX`** at a pair in the splicing core. -/
theorem crElX_values (hρ : ∀ m, 0 ≤ ρ m) (j : Pr X.B) {x : El C.Λ (toRN (finrank ℝ E)) j} (hp : DmW C ρ α j x) (hc : crE C.Λ (toRN (finrank ℝ E)) X.hβ ρ α j x) :
    ∃ G : Bool → ℝ × ℝ → SFT.Orbit.Tgt (Fin (finrank ℝ E)), (∀ b, ContDiff ℝ 1 (G b)) ∧ (∀ b (z : ℝ × ℝ), 0 < z.1 → (aX C ρ α j x ≠ 0 → z.1 < glLength (aX C ρ α j x)) → neckX C ρ α j b x z = upT _ (G b z)) ∧
      ∀ (hk : 2 ≤ 2 + 0) g, IsRep hk (crElX 𝒵 𝒩 ρ α j x) g → ∀ b (z : ℝ × ℝ), 0 < z.1 → (aX C ρ α j x ≠ 0 → z.1 < glLength (aX C ρ α j x)) →
        g (!b) z = (open Classical in if aX C ρ α j x = 0 then 1 else X.β (z.1 - glLength (aX C ρ α j x) / 2 - 2)) • sideSgn (!b) • dbarAt (chA 𝒵 𝒩 α j) (G b) z := by
  classical
  rcases j with z | e
  · set Z := 𝒵 z with hZ
    set v := vI X ρ z x.1 with hv
    set w := x.2 with hw
    have h1 := (Z.core ρ α x 0 v (by rw [cenPar, zero_add]; rfl) (Z.mem_D' hρ hp).1 (hρ _)).1 hc
    have h2 := congrArg (unswapSc (finrank ℝ E) _ _ _ 0) h1
    obtain ⟨f, hf⟩ := exists_isRep_one (show 2 ≤ 2 + 1 + 0 by norm_num) (unswapSc (finrank ℝ E) _ _ _ 0 w)
    have ha := Z.a_eq' (ρ := ρ) (α := α) x
    have hr : aX C ρ α (.inl z) x ≠ 0 → 0 < v.1 := fun h0 => (hρ _).lt_of_ne' (glE_iface_ne h0)
    have ha4 : ‖(Z.nk 0).a v‖ < 1 / 4 := (Z.nk 0).small v (Z.mem_D' hρ hp).1
    refine ⟨halfG (Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phX 0)) (Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phY Z.P.1.k 0)) X.β Z.P.1.T v.2.1 v.2.2.1 v (aX C ρ α (.inl z) x) f,
      fun b => contDiff_halfG X.hβ _ _ _ _ _ (fun b => (hf.cls b).contDiff_one (by omega)) b, ?_, fun hk g hg b y hy hy' => ?_⟩
    · exact fun b y hy hy' => Z.neckX_eq hρ hp (fun b y hy => isRep_unswap _ hf b hy) b hy hy'
    · have := crPartH_values (N := Z.nk 0) ha4 (isHol_dataAt Z.P.2 Z.rep Z.c Z.hA Z.ext (contDiff_phX 0) v) (isHol_dataAt Z.P.2 Z.rep Z.c Z.hA Z.ext (contDiff_phY _ 0) v) (fun _ => rfl)
        (fun h0 => matching_dataAt Z.c Z.γ.2 Z.hA (k_ne_zero Z.P.1) 0 (Z.mem_D' hρ hp).1 (hr (ha ▸ h0))) v.2.1 v.2.2.1 h2 hf hg b hy (by rw [ha]; exact hy')
      rw [ha] at this
      exact this
  · set Z := 𝒩 e with hZ
    set v := (α e, (toRN (finrank ℝ E)).symm x.1.2) with hv
    have h1 := (C.crE_node_iff e (contDiff_nodeJ Z.hA) (contDiff_nodeVal 0) isOpen_nodeDom (g := Prod.fst) contDiff_fst.contDiffOn (fun p hp => mem_ball_zero_iff.1 (show p.1 ∈ ball (0 : ℂ) (1 / 4) from hp))
      (v := v) (mem_ball_zero_iff.2 hp) ρ α rfl x).1 hc
    have h2 := congrArg (unswapSc (finrank ℝ E) _ _ _ 0) h1
    obtain ⟨f, hf⟩ := exists_isRep_one (show 2 ≤ 2 + 1 + 0 by norm_num) (unswapSc (finrank ℝ E) _ _ _ 0 x.2)
    refine ⟨halfG (nodeVarData Z.hA 0) (nodeVarData Z.hA 0) X.β 0 x.1.1 x.1.1 v (aX C ρ α (.inr e) x) f,
      fun b => contDiff_halfG X.hβ _ _ _ _ _ (fun b => (hf.cls b).contDiff_one (by omega)) b, ?_, fun hk g hg b y hy hy' => ?_⟩
    · exact fun b y hy hy' => Z.neckX_eq (fun b y hy => isRep_unswap _ hf b hy) b hy hy'
    · exact (crPartH_values (N := nodeVarNeck Z.hA 0) (Dx := nodeVarData Z.hA 0) (Dy := nodeVarData Z.hA 0) (v := v) hp (SFT.Node.isHol_crData _ _ _) (SFT.Node.isHol_crData _ _ _) (fun _ => rfl)
        (fun h0 => SFT.Node.matching_crData _ _ _ _) x.1.1 x.1.1 h2 hf hg b hy hy')

/-! ## 3. The projection and the fibre -/

open Fredholm in
/-- The projection of the splicing at an interface pair is the one of the neck, for every `IfaceChart`. -/
theorem IfaceChart.proj_eq {z : IfacePair X.B} (Z : IfaceChart C z) (hρ : ∀ m, 0 ≤ ρ m) {x : El C.Λ (toRN (finrank ℝ E)) (.inl z)} (hx : x ∈ dmE C.Λ (toRN (finrank ℝ E)) ρ α (.inl z)) :
    (pjE C ρ α (.inl z) x).2 = swapSc (finrank ℝ E) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) 0
      ((Z.nk 0).projOp (ℓ := 3) (by norm_num) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (vI X ρ z x.1) 0 (unswapSc (finrank ℝ E) _ _ _ 0 x.2)) := by
  obtain ⟨P, γ, c, A, hA, hP, hγ, hγ', hΦ, hE, -⟩ := Z
  have hT : perOf X.B z.1.1 = P.1.T := by rw [perOf, hP]; rfl
  have hk : covOf X.B z.1.1 = P.1.k := by rw [covOf, hP]; rfl
  have hloop : kLoop C.Λ (toRN (finrank ℝ E)) z = hatLoop c := funext fun θ => by
    have h1 : C.κ z.1.1 = C.Λ.ch (.inl z) := C.Λ.ch_eq (.inl z, false)
    rw [kLoop, hatLoop, ← h1, hΦ, hγ']; rfl
  have hvel : ∀ u : ℝ, loopVel (orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) u = toRN (finrank ℝ E) (deriv c.hat u) := fun u => by
    rw [← deriv_hatLoop c γ.2 u, ← hloop]; rfl
  have hG : velG (orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) 0 = c.energy := by
    rw [velG, OrbitChart.energy, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [velAverage_zero, add_zero]
    rw [hvel, PiLp.inner_apply]
    rfl
  have hcore : IsCoreLoops (kB C.Λ (toRN (finrank ℝ E)) z) (c.loops γ.2 hA P.1.k) := by
    have hB : (kB C.Λ (toRN (finrank ℝ E)) z).ρ 0 = c.energy⁻¹ := by
      have h1 := (kB C.Λ (toRN (finrank ℝ E)) z).eq 0 (by rw [abs_zero]; exact (kB C.Λ (toRN (finrank ℝ E)) z).η_pos)
      rw [hG] at h1
      exact eq_inv_of_mul_eq_one_left h1
    refine ⟨fun i u => ?_, fun i u => ?_, fun i u => ?_, fun i u => ?_⟩
    · cases i <;> rfl
    · rw [hvel]; cases i <;> rfl
    · cases i <;> rfl
    · rw [hvel, hB]
      cases i with
      | none => exact (mul_zero _).symm
      | some i => rfl
  have hk0 : ((P.1.k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast k_ne_zero P.1
  have hvD : vI X ρ z x.1 ∈ (c.neck γ.2 hA (k_ne_zero P.1) P.1.T 0).D := by
    have h1 : vI X ρ z x.1 ∈ corePar (perOf X.B z.1.1) := hx.1
    rw [hT] at h1
    change cenPar 0 (vI X ρ z x.1) ∈ corePar P.1.T
    rw [cenPar, zero_add]; exact h1
  have key := linProj_eq_orbitNeck X.hβ (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) hk0 P.1.T hcore 0 hvD (hρ _) x.2
  rw [show cenPar 0 (vI X ρ z x.1) = (ρ (ifaceIdx X.hB z), x.1) by rw [cenPar, zero_add]; rfl] at key
  refine Eq.trans ?_ key
  exact linProj_congr X.hβ _ _ _ _ (congrArg Nat.cast hk) hT _ _

/-- **The Cauchy–Riemann part depends only on the projection of the element.** -/
theorem crElX_pjE (hρ : ∀ m, 0 ≤ ρ m) (j : Pr X.B) {x : El C.Λ (toRN (finrank ℝ E)) j} (hx : x ∈ dmE C.Λ (toRN (finrank ℝ E)) ρ α j) : crElX 𝒵 𝒩 ρ α j (pjE C ρ α j x) = crElX 𝒵 𝒩 ρ α j x := by
  rcases j with z | e
  · have h1 := congrArg (unswapSc (finrank ℝ E) _ _ _ 0) ((𝒵 z).proj_eq hρ hx)
    have h2 := ((𝒵 z).nk 0).projOp_idem (ℓ := 3) (h0 := (δ.wt_pos (X.B.orbit z.1.1)).le) (hmono := δ.wt_mono _) (by norm_num) X.hβ ((𝒵 z).mem_D' (α := α) hρ hx.1) 0 (unswapSc (finrank ℝ E) _ _ _ 0 x.2)
    change crPartH _ _ _ _ _ _ _ _ _ _ (unswapSc (finrank ℝ E) _ _ _ 0 (pjE C ρ α (.inl z) x).2) = crPartH _ _ _ _ _ _ _ _ _ _ _
    rw [h1]
    exact congrArg (fun k => gluCut 2 _ _ _ X.hβ _ _ 0 (crPair _ _ _ _ _ _ 0 (_, gluCut (2 + 1) _ _ _ X.hβ _ _ 0 k))) h2
  · have h2 := (nodeVarNeck (𝒩 e).hA 0).projOp_idem (ℓ := 3) (h0 := (δ.wt_pos none).le) (hmono := δ.wt_mono _) (by norm_num) X.hβ (p := (α e, (toRN (finrank ℝ E)).symm x.1.2)) ⟨mem_ball_zero_iff.2 hx, mem_univ _⟩ 0 (unswapSc (finrank ℝ E) _ _ _ 0 x.2)
    have h1 : (pjE C ρ α (.inr e) x).2 = swapSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) 0 ((nodeVarNeck (𝒩 e).hA 0).projOp (ℓ := 3) (by norm_num) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (α e, (toRN (finrank ℝ E)).symm x.1.2) 0 (unswapSc (finrank ℝ E) _ _ _ 0 x.2)) :=
      (projOp_congr X.hβ (nodeVarNeck (𝒩 e).hA 0) (ndNeck (finrank ℝ E)) (p := (α e, (toRN (finrank ℝ E)).symm x.1.2)) (p' := α e) ⟨mem_ball_zero_iff.2 hx, mem_univ _⟩ (mem_ndNeck hx) rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) x.2)
    have h3 := congrArg (unswapSc (finrank ℝ E) _ _ _ 0) h1
    change crPartH _ _ _ _ _ _ _ _ _ _ (unswapSc (finrank ℝ E) _ _ _ 0 (pjE C ρ α (.inr e) x).2) = crPartH _ _ _ _ _ _ _ _ _ _ _
    rw [h3]
    exact congrArg (fun k => gluCut 2 _ _ _ X.hβ _ _ 0 (crPair _ _ _ _ _ _ 0 (_, gluCut (2 + 1) _ _ _ X.hβ _ _ 0 k))) h2

/-- **The pair `crElX` is in the fibre**: it is fixed by the projection `𝑓̂_a ⊕̂_a`. -/
theorem crElX_fixed (j : Pr X.B) {x : El C.Λ (toRN (finrank ℝ E)) j} (hx : x ∈ dmE C.Λ (toRN (finrank ℝ E)) ρ α j) :
    gluCut 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) X.hβ (Option (Fin (finrank ℝ E))) (aX C ρ α j x) 0 (crElX 𝒵 𝒩 ρ α j x) = crElX 𝒵 𝒩 ρ α j x := by
  have ha : ‖aX C ρ α j x‖ < SFT.stepRad 3 := (norm_glE hx).trans_le (SFT.quarter_le_stepRad (by norm_num))
  rcases j with z | e
  · rw [← (𝒵 z).a_eq' (ρ := ρ) (α := α) x] at ha ⊢
    exact SFT.gluCut_idem X.hβ ha _ _
  · exact SFT.gluCut_idem X.hβ ha _ _

/-- **The two halves of the pair `crElX`** for `s ≥ R/2 + 1`. -/
theorem crElX_far (j : Pr X.B) {x : El C.Λ (toRN (finrank ℝ E)) j} (hx : x ∈ dmE C.Λ (toRN (finrank ℝ E)) ρ α j) (h0 : aX C ρ α j x ≠ 0) {hk : 2 ≤ 2 + 0} {g : Bool → ℝ × ℝ → SFT.Orbit.Tgt (Fin (finrank ℝ E))}
    (hg : IsRep hk (crElX 𝒵 𝒩 ρ α j x) g) (b : Bool) (s t : ℝ) :
    (glLength (aX C ρ α j x) / 2 + 3 ≤ s → g b (s, t) = 0) ∧ (glLength (aX C ρ α j x) / 2 + 1 ≤ s → s < glLength (aX C ρ α j x) →
      g b (s, t) = X.β (s - glLength (aX C ρ α j x) / 2 - 2) • g (!b) (glLength (aX C ρ α j x) - s, glTwist (aX C ρ α j x) - t)) := by
  have h1 := norm_glE hx
  have h2 : IsRep hk (gluCut 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) X.hβ (Option (Fin (finrank ℝ E))) (aX C ρ α j x) 0 (crElX 𝒵 𝒩 ρ α j x)) g := by rw [crElX_fixed 𝒵 𝒩 j hx]; exact hg
  have hR := SFT.Orbit.three_lt_glLength h0 h1
  refine ⟨fun hs => gluCut_zero_values X.hβ h0 h1 hk h2 b hs, fun hs hs' => ?_⟩
  obtain ⟨h3, h4⟩ := gluCut_values X.hβ h0 h1 hk hg h2 t (by linarith) hs'
  cases b
  · have e : X.β (glLength (aX C ρ α j x) / 2 - s) = 1 := X.hβ.one_of_le _ (by linarith)
    rw [h4, e, one_smul, sub_self, zero_smul, add_zero]; rfl
  · have e : X.β (s - glLength (aX C ρ α j x) / 2) = 0 := X.hβ.zero_of_ge (by linarith)
    rw [h3, e, zero_smul, zero_add, sub_zero, one_smul]; rfl

end SFT.Filler
