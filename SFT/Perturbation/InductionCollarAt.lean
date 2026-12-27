import SFT.Perturbation.InductionAtPoint
import SFT.Perturbation.InductionMiddle

/-!
# The collar formula at a building near a broken one

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, D1.7.

Let `q = Ψ(x₀)` be a member of a chart at `p`, whose pieces `q_c` are isomorphic to members of charts at parts of `p`. **`isCollarAt_of_parts`**: if the buildings near `x₀` have the values of `Λ` in their decompositions near the identity of `p`, and the buildings near the `q_c` have good decompositions, with the functors `Λ_c`, then `Λ` is given near `q` by the collar formula with the `Λ_c`.

* `PieceGood`, **`exists_pieceGood`**: the conditions on one piece of a building near `q`, and that they hold near the centre.
* **`exists_composition`**: every exact decomposition near the identity of a building near `q`, at a large scale and depth, can be composed with the decompositions of its pieces; the composition is near the identity of `p`.

The proof: a decomposition of a building near `q` at a large scale `σ'` and a large depth `L'` is composed with the decompositions of its pieces at `σ`, `L`. At the ends the coordinates differ by factors of absolute value between `1` and `e^{2π(L' - L)}`: this determines first `σ'` and then `L'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]

/-! ## 1. One part -/

/-- **The members of a chart near its centre have one floor and no trivial cylinders**, if this holds for the centre. The chart need not be full: its members near the centre are isomorphic to members of a full chart (`ChartData.IsFull.eventually_isPlain`). -/
theorem ChartData.eventually_isPlain_glued {Z : ChartData δ} (h : (Z.glued Z.center Z.center_mem).IsPlain) : ∀ᶠ r in 𝓝 Z.center, ∀ hr : r ∈ Z.O, (Z.glued r hr).IsPlain := by
  obtain ⟨A, hA, ⟨Φ⟩⟩ := SFT.Perturbation.exists_center (Z.glued Z.center Z.center_mem)
  let Φ₀ : Building.Iso (Z.toFam.glued Z.toFam.center Z.toFam.center_mem) (A.glued A.center A.center_mem) := Φ
  let C : FamChange Z.toFam A A.center_mem Φ₀ := (FamChange.nonempty _ Φ₀).some
  filter_upwards [C.eventually_iso, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually (hA.eventually_isPlain (h.iso Φ)))] with r r1 r2 hr
  obtain ⟨hp, -⟩ := mem_toFam hr
  obtain ⟨-, -, hq, F, -⟩ := r1 hp
  exact r2 hp hq (γ := Z.glued r hr) F

section One

variable {y : Building H 3 (δ.δ 0).δ} [y.Partition] {A : ChartData δ} {Xb : y.floorPieces → ChartData δ} (Φ : Building.Iso y (A.glued A.center A.center_mem)) (Φb : ∀ b, Building.Iso (y.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))
  (db : y.floorPieces → DiscFam δ) (Λb : y.floorPieces → FormSpace δ → ℚ≥0) (Λ : FormSpace δ → ℚ≥0) (d : DiscFam δ) (σ : ℝ) (U : ∀ b, Set ((Xb b).Sp 0)) (𝒩 : PieceTest Φ Φb) (L : ℝ) (𝒜 : Set (Σ b, (NodedSurface.sigma (Xb b).Y).S)) (T : ∀ (x : A.Sp 0) (b), (NodedSurface.sigma (Xb b).Y).S → (surf A x).S)
  {ρ : A.Sp 0} {hρ : ρ ∈ A.O} {Z : ChartData δ} {Φ₀ : Building.Iso (Z.toFam.glued Z.toFam.center Z.toFam.center_mem) (A.glued ρ hρ)} (C : FamChange Z.toFam A hρ Φ₀)

/-- **The conditions on one piece** `Ψ(r)`, `r ∈ Z`: it is isomorphic over the transition to a member `s = f(r)` of the chart `A` at a part, which is plain and has good decompositions; and in all these the coordinates at the ends, compared with those of `Z` at the scale `σ'`, differ by factors between `a e^{σ' - σ}` and `m e^{σ' - σ}`. -/
def PieceGood (a m : chartEnds Xb → ℝ) (r : Z.Sp 0) : Prop :=
  ∀ hO : r ∈ Z.O, ∃ (hp : r ∈ Z.toFam.O) (hq : C.f r ∈ A.O) (F : Building.Iso (Z.toFam.glued r hp) (A.glued (C.f r) hq)), C.Over hp hq F ∧ (A.glued (C.f r) hq).IsPlain ∧ GoodAt Φ Φb db Λb Λ d σ U 𝒩 L 𝒜 T (C.f r) ∧
    ∀ e : chartEnds Xb, e.1 ∉ 𝒜 → ∀ G : DecAt A Xb db σ L 𝒜 T (C.f r) hq, G.D.CarriesDiscs d → ∀ (σ' : ℝ) (w : (Z.glued r hO).dom.S), w = F.φ.symm.φ (G.Ψ₀.φ.φ (G.D.Θ (endAt G.Ψ e))) → ∀ h' ∈ normDiscs Z d σ' r hO w,
      ∃ k : ℂ, a e * Real.exp (σ' - σ) ≤ ‖k‖ ∧ ‖k‖ ≤ m e * Real.exp (σ' - σ) ∧ ∀ᶠ v in 𝓝 (endAt G.Ψ e).2, h'.1 (F.φ.symm.φ (G.Ψ₀.φ.φ (G.D.Θ ⟨e.1.1, v⟩))) = k * G.D.φ (endAt G.Ψ e) v

variable {Φ Φb db Λb Λ d σ U 𝒩 L 𝒜 T}

/-- **The conditions hold near the centre**, if they hold near `ρ` for the chart `A`, and the centre of `Z` is plain. -/
theorem exists_pieceGood {W : Set (Building H 3 (δ.δ 0).δ)} (hd : IsDiscField W d) (hW : Z.glued Z.center Z.center_mem ∈ W) (hpl : (Z.glued Z.center Z.center_mem).IsPlain) (hG : ∀ᶠ s in 𝓝 ρ, GoodAt Φ Φb db Λb Λ d σ U 𝒩 L 𝒜 T s)
    (hT : ∀ e : chartEnds Xb, e.1 ∉ 𝒜 → ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ ≠ 0 → SurfCont A id (fun x => T x e.1.1) ρ (((Xb e.1.1).𝓕.𝔅.free e.1.2 (chartEnds_mem e)).symm ζ)) :
    ∃ a m : chartEnds Xb → ℝ, (∀ e, 0 < a e) ∧ ∀ᶠ r in 𝓝 Z.center, PieceGood Φ Φb db Λb Λ d σ U 𝒩 L 𝒜 T C a m r := by
  have hplρ : (A.glued ρ hρ).IsPlain := hpl.iso (α' := A.glued ρ hρ) Φ₀
  obtain ⟨G₀, -⟩ := hG.self_of_nhds hρ
  have h0 : ∀ e : chartEnds Xb, ∃ a m : ℝ, 0 < a ∧ (e.1 ∉ 𝒜 → ∀ᶠ r in 𝓝 Z.center, ∀ (hp : r ∈ Z.toFam.O) (hq : C.f r ∈ A.O) (F : Building.Iso (Z.toFam.glued r hp) (A.glued (C.f r) hq)) (hpO : r ∈ Z.O), C.Over hp hq F → (A.glued (C.f r) hq).IsPlain → Z.glued r hpO ∈ W →
      ∀ G : DecAt A Xb db σ L 𝒜 T (C.f r) hq, G.D.CarriesDiscs d → ∀ (σ' : ℝ) (x : (Z.glued r hpO).dom.S), x = F.φ.symm.φ (G.Ψ₀.φ.φ (G.D.Θ (endAt G.Ψ e))) → ∀ h' ∈ normDiscs Z d σ' r hpO x,
        ∃ κ : ℂ, a * Real.exp (σ' - σ) ≤ ‖κ‖ ∧ ‖κ‖ ≤ m * Real.exp (σ' - σ) ∧ ∀ᶠ y in 𝓝 (endAt G.Ψ e).2, h'.1 (F.φ.symm.φ (G.Ψ₀.φ.φ (G.D.Θ ⟨e.1.1, y⟩))) = κ * G.D.φ (endAt G.Ψ e) y) := fun e => by
    by_cases he : e.1 ∈ 𝒜
    · exact ⟨1, 1, one_pos, fun h => absurd he h⟩
    · obtain ⟨a, m, ha, h⟩ := G₀.exists_const hplρ C e he (hT e he) hd.natural
      exact ⟨a, m, ha, fun _ => h⟩
  choose a m ha h1 using h0
  refine ⟨a, m, ha, ?_⟩
  filter_upwards [eventually_all.2 fun e => eventually_imp_distrib_left.2 (h1 e), hd.near Z hW, C.eventually_iso, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hG), ChartData.eventually_isPlain_glued hpl] with r r1 r2 r3 r4 r5 hO
  obtain ⟨hp, -⟩ := mem_toFam hO
  obtain ⟨-, -, hq, F, hF⟩ := r3 hp
  have hplr : (A.glued (C.f r) hq).IsPlain := (r5 hO).iso (α' := A.glued (C.f r) hq) F
  exact ⟨hp, hq, F, hF, hplr, r4 hp, fun e he G hG σ' w hw h' hh' => r1 e he hp hq F hO hF hplr (r2 hO) G hG σ' w hw h' hh'⟩

end One

/-! ## 2. The composition near `q` -/

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {db : p.floorPieces → DiscFam δ} {Λb : p.floorPieces → FormSpace δ → ℚ≥0}
  {x₀ : X.Sp 0} (hx₀ : x₀ ∈ X.O) [(X.glued x₀ hx₀).Partition] {y₀ : (X.glued x₀ hx₀).floorPieces → Building H 3 (δ.δ 0).δ} [∀ c, (y₀ c).Partition] (κ : (Σ c, (y₀ c).floorPieces) ≃ p.floorPieces) {A : (X.glued x₀ hx₀).floorPieces → ChartData δ} {Φc : ∀ c, Building.Iso (y₀ c) ((A c).glued (A c).center (A c).center_mem)}
  {Ψp : ∀ c b', Building.Iso ((y₀ c).piece b') ((Xb (κ ⟨c, b'⟩)).glued (Xb (κ ⟨c, b'⟩)).center (Xb (κ ⟨c, b'⟩)).center_mem)}

/-- **The composition near `q`.** For all charts `Z` at `q` and `Z_c` at the pieces `q_c`, all large `σ'`, and all large `L'`: every exact decomposition near the identity at `(σ', L')` of a building near `q` can be composed with decompositions at `(σ, L)` of its pieces, which are near parts of `p`. The composition is near the identity of `p`, and it carries the same fields of discs as the outer decomposition. -/
theorem exists_composition {d : (X.glued x₀ hx₀).floorPieces → DiscFam δ} {W : (X.glued x₀ hx₀).floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hd : ∀ c, IsDiscField (W c) (d c)) (hW : ∀ c, (X.glued x₀ hx₀).piece c ∈ W c) {Λ' : (X.glued x₀ hx₀).floorPieces → FormSpace δ → ℚ≥0}
    {σ L : ℝ} (hL : 0 < L) {U : ∀ b, Set ((Xb b).Sp 0)} {𝒩 : PieceTest Φ Φb} {𝒩₁ : ∀ c, PieceTest (Xb := fun b' => Xb (κ ⟨c, b'⟩)) (Φc c) (Ψp c)}
    {𝒜 : ∀ c, Set (Σ b' : (y₀ c).floorPieces, (NodedSurface.sigma (Xb (κ ⟨c, b'⟩)).Y).S)} {T : ∀ c, ∀ (x : (A c).Sp 0) (b' : (y₀ c).floorPieces), (NodedSurface.sigma (Xb (κ ⟨c, b'⟩)).Y).S → (surf (A c) x).S}
    -- the pieces of `q` and their decompositions
    {ρ : ∀ c, (A c).Sp 0} {hρ : ∀ c, ρ c ∈ (A c).O} (Θ : ∀ c, Building.Iso ((A c).glued (ρ c) (hρ c)) ((X.glued x₀ hx₀).piece c))
    (hG : ∀ c, ∀ᶠ s in 𝓝 (ρ c), GoodAt (Xb := fun b' => Xb (κ ⟨c, b'⟩)) (Φc c) (Ψp c) (fun b' => db (κ ⟨c, b'⟩)) (fun b' => Λb (κ ⟨c, b'⟩)) (Λ' c) (d c) σ (fun b' => U (κ ⟨c, b'⟩)) (𝒩₁ c) L (𝒜 c) (T c) s)
    (hT : ∀ c (e : chartEnds fun b' => Xb (κ ⟨c, b'⟩)), e.1 ∉ 𝒜 c → ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ ≠ 0 → SurfCont (A c) id (fun x => T c x e.1.1) (ρ c) (((Xb (κ ⟨c, e.1.1⟩)).𝓕.𝔅.free e.1.2 (chartEnds_mem e)).symm ζ))
    -- the tests
    {j : (X.glued x₀ hx₀).floorPieces → ℕ} {K : ∀ c, Fin (j c) → Set (NodedSurface.sigma (A c).Y).S} {V : ∀ c, Fin (j c) → Set (NodedSurface.sigma X.Y).S} (hK : ∀ c i, Core (A c) (K c i))
    (hKd : ∀ c i, ∀ z ∈ K c i, z ∈ MultiDisks.dom (A c).𝓕.𝔅.𝒟 (gluePar (ρ c).1)) (hV : ∀ c i, IsOpen (V c i))
    (hKV : ∀ c i, ∀ z ∈ K c i, ∃ s ∈ V c i, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1) ∧ (X.glued x₀ hx₀).pieceIncl c ((Θ c).φ.φ ((A c).pr (ρ c) z)) = X.pr x₀ s)
    (htest : ∀ c b' i, ∃ i₁ i₂, (𝒩₁ c).C b' i₁ = 𝒩.C (κ ⟨c, b'⟩) i ∧ (𝒩₁ c).V b' i₁ ⊆ K c i₂ ∧ V c i₂ ⊆ 𝒩.V (κ ⟨c, b'⟩) i)
    {N₀ : Set (X.Sp 0)} (hN₀ : N₀ ∈ 𝓝 x₀)
    (Z : ChartData δ) (Zc : (X.glued x₀ hx₀).floorPieces → ChartData δ) (Φq : Building.Iso (X.glued x₀ hx₀) (Z.glued Z.center Z.center_mem)) (Φqc : ∀ c, Building.Iso ((X.glued x₀ hx₀).piece c) ((Zc c).glued (Zc c).center (Zc c).center_mem)) :
    ∀ᶠ σ' in atTop, ∃ Uo : ∀ c, Set ((Zc c).Sp 0), (∀ c, Uo c ∈ 𝓝 (Zc c).center) ∧ ∃ 𝒩o : PieceTest Φq Φqc, ∀ᶠ L' in atTop, ∀ᶠ r in 𝓝 Z.center, ∀ (hr : r ∈ Z.O) (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (Z.glued r hr)) (rc : ∀ c, (Zc c).Sp 0) (hrc : ∀ c, rc c ∈ (Zc c).O)
      (y : (X.glued x₀ hx₀).floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ c, Building.Iso (y c) ((Zc c).glued (rc c) (hrc c))) (D' : Decomposition stdRho L' d y α), (∀ c, rc c ∈ Uo c) → D'.IsExact (fun c => pullDiscs (Ψ c) (normDiscs (Zc c) (d c) σ' (rc c) (hrc c))) → D'.IsNearId Φq Φqc 𝒩o Ψ₀ Ψ →
        ∃ x ∈ N₀, ∃ (hx : x ∈ X.O) (F : Building.Iso (Z.glued r hr) (X.glued x hx)) (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (D'' : Decomposition stdRho L db β' α), (∀ b, q' b ∈ U b) ∧
          D''.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ (q' b) (hq' b))) ∧ D''.IsNearId Φ Φb 𝒩 (Ψ₀.trans F) Ψ' ∧ (∀ d₀ : DiscFam δ, D''.CarriesDiscs d₀ ↔ D'.CarriesDiscs d₀) ∧ ∀ e v, D'.IsCollarValue Λ' e v → D''.IsCollarValue Λb e v := by
  let C : FamChange Z.toFam X hx₀ Φq.symm := (FamChange.nonempty _ _).some
  let Cc : ∀ c, FamChange (Zc c).toFam (A c) (hρ c) ((Φqc c).symm.trans (Θ c).symm) := fun c => (FamChange.nonempty _ _).some
  obtain ⟨𝒩o, T₁, o1, o2⟩ := exists_outerTest hx₀ Φq Φqc Θ hK hKd hV hKV C Cc
  choose a m ha hP using fun c => exists_pieceGood (Cc c) (hd c) ((hd c).invariant _ _ ⟨Φqc c⟩ (hW c)) ((Building.isPlain_piece c).iso (Φqc c)) (hG c) (hT c)
  have hσ : ∀ᶠ σ' : ℝ in atTop, ∀ c e, 1 ≤ a c e * Real.exp (σ' - σ) := eventually_all.2 fun c => eventually_all.2 fun e =>
    ((Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-σ) tendsto_id)).const_mul_atTop (ha c e)).eventually_ge_atTop 1
  filter_upwards [hσ] with σ' hσ
  have hL' : ∀ᶠ L' : ℝ in atTop, ∀ c e, m c e * Real.exp (σ' - σ) ≤ Real.exp (2 * Real.pi * (L' - L)) := eventually_all.2 fun c => eventually_all.2 fun e =>
    (Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_right _ (-L) tendsto_id).const_mul_atTop (mul_pos two_pos Real.pi_pos))).eventually_ge_atTop _
  refine ⟨_, fun c => Filter.Eventually.and (hP c) (Filter.Eventually.and (o1 c) ((hd c).near (Zc c) ((hd c).invariant _ _ ⟨Φqc c⟩ (hW c)))), 𝒩o, ?_⟩
  filter_upwards [hL', eventually_ge_atTop (L + 2)] with L' hL' hLL
  filter_upwards [C.eventually_iso, o2, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hN₀)] with r h4 h5 h6 hr α Ψ₀ rc hrc y Ψ D' u1 u2 u3
  obtain ⟨hr', -⟩ := mem_toFam hr
  obtain ⟨-, -, hx, F, hF⟩ := h4 hr'
  choose hp hs Fc hFc hpl hGc hc using fun c => (u1 c).1 (hrc c)
  refine ⟨C.f r, h6 hr', hx, F, ?_⟩
  refine exists_composed_near (Λ' := Λ') (𝒩 := 𝒩) κ hL hs hpl hGc hx hr F hrc Fc hLL Ψ₀ Ψ u2 hd (fun c => (hd c).invariant _ _ ⟨Fc c⟩ ((u1 c).2.2 (hrc c))) (fun c e he G hG w hw h' hh' => ?_) fun c b' i z hz => ?_
  · obtain ⟨k, k1, k2, k3⟩ := hc c e he G hG σ' w hw h' hh'
    exact ⟨k, (hσ c e).trans k1, k2.trans (hL' c e), k3⟩
  · obtain ⟨i₁, i₂, e1, e2, e3⟩ := htest c b' i
    refine ⟨i₁, e1 ▸ hz, fun t ht => ?_⟩
    obtain ⟨i', t', f1, f2, f3⟩ := (u1 c).2.1 (hp c) (hs c) (Fc c) (hFc c) i₂ t (e2 ht)
    obtain ⟨s₁, f4, f5⟩ := u3 c i' t' f1
    obtain ⟨s₂, f6, -, f7⟩ := h5 hr' hx F hF c i₂ s₁ (f3 f4)
    exact ⟨s₂, e3 f6, (congrArg (fun u => F.φ.φ (Ψ₀.φ.φ (D'.Θ ⟨c, (Ψ c).φ.symm.φ u⟩))) f2).trans ((congrArg F.φ.φ f5).trans f7)⟩

end SFT
