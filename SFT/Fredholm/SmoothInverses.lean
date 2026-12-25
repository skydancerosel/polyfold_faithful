import SFT.Fredholm.GluedFamilyAt
import SFT.Fredholm.ConstantSummand

/-!
# Families with constants over a partial quadrant, and their inverses

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4 and §4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3
(stated there without proof); Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §3.7.

* `isPartialQuadrant_pi`: a finite product of partial quadrants in spaces of finite dimension is a partial quadrant.
* `IsConstFamily Ct T S`: `S_b(c, x) = T_b x + Z x + K_b c + R_b(c, x)` as in `ConstPert`, at every parameter near `0`, and `(b, c, x) ↦ S_b(c, x)` is sc-smooth.
* `HasSmoothInverses Ct S`: `S_0` is sc-Fredholm, and for every splitting there is one neighbourhood of `0` for all levels on which the operators `P_Y S_b|_X` are sc-isomorphisms, with a lower bound on every
  level, and their inverses form an sc-smooth family. These are the data in `theorem_3_7_1_of_family`.
* **`HasParametrices.hasSmoothInverses`**: this holds for all families `IsConstFamily`, if `T` has parametrices near `0`.
* `Necks.isScSmooth_op`: the family `D + ∑ η'_n (L_n(b_n) - L_n(0)) ρ_n` is sc-smooth, if the `L_n` are.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Topology Filter Set Function Polyfold
open GWMemoir GWMemoir.General
open GWMemoir.Neck (isScDomain_famDom)

noncomputable section

namespace SFT.Fredholm

/-! ## 1. Partial quadrants in spaces of finite dimension -/

section PiQuadrant

/-- The set where finitely many independent linear functions are `≥ 0` is a partial quadrant. -/
theorem isPartialQuadrant_of_surjective {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} (l : V →ₗ[ℝ] Fin k → ℝ) (hl : Surjective l) :
    IsPartialQuadrant (ScBanach.const V) {v : V | ∀ i, 0 ≤ l v i} := by
  obtain ⟨r, hr⟩ := l.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hl)
  have hr' : ∀ y, l (r y) = y := fun y => LinearMap.congr_fun hr y
  let e : V ≃ₗ[ℝ] (Fin k → ℝ) × LinearMap.ker l :=
    { toFun := fun v => (l v, ⟨v - r (l v), by rw [LinearMap.mem_ker, map_sub, hr', sub_self]⟩)
      map_add' := fun v w => Prod.ext (map_add _ _ _) (Subtype.ext (by simp only [map_add, Submodule.coe_add, Prod.snd_add]; abel))
      map_smul' := fun a v => Prod.ext (map_smul _ _ _) (Subtype.ext (by simp only [map_smul, RingHom.id_apply, Prod.smul_snd, Submodule.coe_smul, smul_sub]))
      invFun := fun p => r p.1 + p.2.1
      left_inv := fun v => by simp
      right_inv := fun p => by
        have h1 : l (r p.1 + p.2.1) = p.1 := by rw [map_add, hr', LinearMap.mem_ker.1 p.2.2, add_zero]
        exact Prod.ext h1 (Subtype.ext (by simp only [h1]; abel)) }
  exact ⟨k, ScBanach.const (LinearMap.ker l), { lvl := fun _ => e.toContinuousLinearEquiv, incl_comm := fun _ _ => rfl }, rfl⟩

/-- Every partial quadrant in a space of finite dimension is of this form. -/
theorem exists_surjective_of_isPartialQuadrant {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {C : Set V} (h : IsPartialQuadrant (ScBanach.const V) C) :
    ∃ (k : ℕ) (l : V →ₗ[ℝ] Fin k → ℝ), Surjective l ∧ C = {v : V | ∀ i, 0 ≤ l v i} := by
  obtain ⟨k, W, T, rfl⟩ := h
  exact ⟨k, (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (W 0)).toLinearMap ∘ₗ (T.lvl 0).toLinearEquiv.toLinearMap, fun y => by
    obtain ⟨v, hv⟩ := (T.lvl 0).surjective ((y, 0) : (Fin k → ℝ) × W 0)
    exact ⟨v, congrArg Prod.fst hv⟩, rfl⟩

/-- **A finite product of partial quadrants** in spaces of finite dimension is a partial quadrant. -/
theorem isPartialQuadrant_pi {𝒩 : Type} [Fintype 𝒩] {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)] {C : ∀ n, Set (V n)}
    (h : ∀ n, IsPartialQuadrant (ScBanach.const (V n)) (C n)) : IsPartialQuadrant (ScBanach.const (∀ n, V n)) (univ.pi C) := by
  choose k l hl hC using fun n => exists_surjective_of_isPartialQuadrant (h n)
  let f := Fintype.equivFin (Σ n, Fin (k n))
  let L : (∀ n, V n) →ₗ[ℝ] Fin (Fintype.card (Σ n, Fin (k n))) → ℝ :=
    { toFun := fun v i => l (f.symm i).1 (v (f.symm i).1) (f.symm i).2
      map_add' := fun v w => funext fun i => by simp
      map_smul' := fun a v => funext fun i => by simp }
  have hL : Surjective L := fun y => by
    choose v hv using fun n => hl n fun j => y (f ⟨n, j⟩)
    refine ⟨v, funext fun i => ?_⟩
    change l (f.symm i).1 (v (f.symm i).1) (f.symm i).2 = y i
    rw [hv]; exact congrArg y (f.apply_symm_apply i)
  have e : univ.pi C = {v : ∀ n, V n | ∀ i, 0 ≤ L v i} := by
    ext v
    simp only [mem_univ_pi, hC, mem_ofPred_eq]
    refine ⟨fun h i => h _ _, fun h n j => ?_⟩
    have h1 : ∀ s : Σ n, Fin (k n), 0 ≤ l s.1 (v s.1) s.2 := fun s => by
      obtain ⟨i, rfl⟩ := f.symm.surjective s
      exact h i
    exact h1 ⟨n, j⟩
  rw [e]
  exact isPartialQuadrant_of_surjective L hL

end PiQuadrant

/-! ## 2. Families with constants -/

section Family

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {E F : ScBanach}

/-- **An sc-smooth family of operators over a partial quadrant with one neighbourhood of `0` for all levels.** The operator `S_0` is sc-Fredholm; for every splitting `E = ker S_0 ⊕ X`, `F = Y ⊕ C`, there are an
open neighbourhood `V` of `0` and sc-isomorphisms `L_b : X → Y`, `L_b = P_Y S_b|_X` for `b ∈ V ∩ C̃`, with `c_m ‖h‖ ≤ ‖L_b h‖` on every level, and `(b, h) ↦ L_b h` and `(b, y) ↦ L_b⁻¹ y` are sc-smooth. -/
def HasSmoothInverses (Ct : Set G) (S : G → ScOperator E F) : Prop :=
  IsScFredholm (S 0) ∧ ∀ s : ScFredholmSplitting (S 0),
    ∃ (V : Set G) (L : G → ScIso (E.ofSubspace s.splitE.2.1) (F.ofSubspace s.splitF.2.1)), IsOpen V ∧ (0 : G) ∈ V ∧
      (∀ b ∈ V ∩ Ct, ∀ m (x : (E.ofSubspace s.splitE.2.1) m), L b m x = ScBanach.IsScSplitting.projOp s.splitF.symm m (S b m (x : E.levelSub s.X m).1)) ∧
      (∀ m, ∃ c > 0, ∀ b ∈ V ∩ Ct, ∀ h : (E.ofSubspace s.splitE.2.1) m, c * ‖h‖ ≤ ‖L b m h‖) ∧
      IsScSmooth (E := ScBanach.paramProd G (E.ofSubspace s.splitE.2.1)) (F := F.ofSubspace s.splitF.2.1) ((V ∩ Ct) ×ˢ univ) (famMap L) ∧
      IsScSmooth (E := ScBanach.paramProd G (F.ofSubspace s.splitF.2.1)) (F := E.ofSubspace s.splitE.2.1) ((V ∩ Ct) ×ˢ univ) (famInv L)

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **The families `S_b(c, x) = T_b x + Z x + K_b c + R_b(c, x)`** over a partial quadrant: `(b, c, x) ↦ S_b(c, x)` is sc-smooth near `b = 0`, and at every parameter `q` near `0` the family has the form `ConstPert`;
the operator `Z` and the constants may depend on `q`. -/
def IsConstFamily (Ct : Set G) (T : G → ScOperator E F) (S : G → ScOperator ((ScBanach.const K).prod E) F) : Prop :=
  ∃ O : Set G, IsOpen O ∧ (0 : G) ∈ O ∧ IsScSmooth (E := ScBanach.paramProd G ((ScBanach.const K).prod E)) (F := F) ((O ∩ Ct) ×ˢ univ) (fun p => S p.1 0 p.2) ∧
    ∀ q : ↥Ct, q.1 ∈ O → ∃ (Z : ScPlus E F) (k : ↥Ct → ScOperator (ScBanach.const K) F), ConstPert (fun b : ↥Ct => T b) Z k (fun b : ↥Ct => S b) q

/-- **One neighbourhood for all levels, for all families with constants**, if the operators `T_b` have parametrices at every parameter near `0`. -/
theorem HasParametrices.hasSmoothInverses {Ct : Set G} (hCt : IsPartialQuadrant (ScBanach.const G) Ct) (h0 : (0 : G) ∈ Ct) {T : G → ScOperator E F} {O : Set G} (hO : IsOpen O) (hO0 : (0 : G) ∈ O)
    (H : HasParametrices (fun b : ↥Ct => T b) {b | b.1 ∈ O}) {S : G → ScOperator ((ScBanach.const K).prod E) F} (hS : IsConstFamily Ct T S) : HasSmoothInverses Ct S := by
  obtain ⟨O', hO', hO0', hs, hc⟩ := hS
  have H' : HasParametrices (fun b : ↥Ct => S b) {b | b.1 ∈ O ∩ O'} := HasParametrices.of_forall fun q hq => by
    obtain ⟨Z, k, h⟩ := hc q hq.2
    exact (H.mono (singleton_subset_iff.2 hq.1)).of_constPert h
  have hsub : (((O ∩ O') ∩ Ct) ×ˢ univ : Set (G × ((ScBanach.const K).prod E) 0)) ⊆ (O' ∩ Ct) ×ˢ univ := prod_mono (fun b hb => ⟨hb.1.2, hb.2⟩) subset_rfl
  have hs' : IsScSmooth (E := ScBanach.paramProd G ((ScBanach.const K).prod E)) (F := F) (((O ∩ O') ∩ Ct) ×ˢ univ) (fun p => S p.1 0 p.2) :=
    IsScSmooth.of_subset (isRelOpenInQuadrant_param hCt (hO.inter hO') _).isScDomain hsub hs
  refine ⟨(H'.isScFredholm (q := ⟨0, h0⟩) ⟨hO0, hO0'⟩).1, fun s => ?_⟩
  obtain ⟨V, L, a1, a2, -, a4, a5, a6, a7⟩ := exists_smooth_inverse_family hCt (hO.inter hO') ⟨hO0, hO0'⟩ h0 H' hs' s
  exact ⟨V, L, a1, a2, a4, a5, a6, a7⟩

/-- **Example**: `S_b(c, x) = T_b x + k c` with fixed constants. -/
theorem isConstFamily_const {Ct : Set G} (hCt : IsPartialQuadrant (ScBanach.const G) Ct) {T : G → ScOperator E F} {O : Set G} (hO : IsOpen O) (hO0 : (0 : G) ∈ O)
    (hT : IsScSmooth (E := (ScBanach.const G).prod E) (F := F) {q | q.1 ∈ O} fun q => T q.1 0 q.2) (k : ScOperator (ScBanach.const K) F) :
    IsConstFamily Ct T fun b => ((T b).comp (sndSc K E)).add (k.comp (fstSc K E)) := by
  have h0 : ∀ m (x : E m), ScPlus.toScOperator (F := F) ⟨fun _ => 0, fun _ _ => map_zero _⟩ m x = 0 := fun m x => map_zero (F.incl m)
  refine ⟨O, hO, hO0, ?_, fun q _ => ⟨⟨fun _ => 0, fun _ _ => map_zero _⟩, fun _ => k, fun m c => tendsto_const_nhds, fun m c x => by rw [h0, add_zero]; rfl, fun m => ⟨fun _ => 0, tendsto_const_nhds,
    Eventually.of_forall fun p c x => ?_⟩⟩⟩
  · have hd := (isRelOpenInQuadrant_param hCt hO ((ScBanach.const K).prod E)).isScDomain
    let a : ScOperator (ScBanach.paramProd G ((ScBanach.const K).prod E)) ((ScBanach.const G).prod E) :=
      ⟨fun m => (ContinuousLinearMap.fst ℝ G (K × E m)).prod ((ContinuousLinearMap.snd ℝ K (E m)).comp (ContinuousLinearMap.snd ℝ G (K × E m))), fun _ _ => rfl⟩
    let b : ScOperator (ScBanach.paramProd G ((ScBanach.const K).prod E)) (ScBanach.const K) := ⟨fun m => (ContinuousLinearMap.fst ℝ K (E m)).comp (ContinuousLinearMap.snd ℝ G (K × E m)), fun _ _ => rfl⟩
    exact ((IsScSmooth.comp hd (isScDomain_famDom hO) hT (a.isScSmooth hd) fun q hq => hq.1.1).add hd ((k.comp b).isScSmooth hd)).congr hd fun q _ => rfl
  · rw [h0, add_zero, zero_mul]
    exact (norm_eq_zero.2 (sub_self (T p m x + k m c))).le

end Family

/-! ## 3. The operators with several necks -/

section Op

variable {𝒩 : Type} [Fintype 𝒩] {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)] {E F : ScBanach}

/-- **The family with several necks is sc-smooth**, if every neck has its own parameter `b_n` and `(b_n, x) ↦ L_n(b_n) x` is sc-smooth. -/
theorem Necks.isScSmooth_op (H : Necks (∀ n, V n) E F 𝒩) (D : ScOperator E F) {L : ∀ n, V n → ScOperator (H.X n) (H.Y n)} (hL : ∀ n b, H.L n b = L n (b n)) {O : ∀ n, Set (V n)} (hO : ∀ n, IsOpen (O n))
    (h : ∀ n, IsScSmooth (E := (ScBanach.const (V n)).prod (H.X n)) (F := H.Y n) {q | q.1 ∈ O n} fun q => L n q.1 0 q.2) :
    IsScSmooth (E := (ScBanach.const (∀ n, V n)).prod E) (F := F) {q | q.1 ∈ univ.pi O} fun q => H.op D 0 q.1 0 q.2 := by
  have hO' : IsOpen (univ.pi O) := isOpen_set_pi finite_univ fun n _ => hO n
  have hd := isScDomain_famDom (X := E) hO'
  let sn : ScOperator ((ScBanach.const (∀ n, V n)).prod E) E := ⟨fun m => ContinuousLinearMap.snd ℝ (∀ n, V n) (E m), fun _ _ => rfl⟩
  have t1 : ∀ n, IsScSmooth (E := (ScBanach.const (∀ n, V n)).prod E) (F := F) {q | q.1 ∈ univ.pi O} fun q => H.η' n 0 (L n (q.1 n) 0 (H.ρ n 0 q.2) - L n 0 0 (H.ρ n 0 q.2)) := fun n => by
    let r : ScOperator ((ScBanach.const (∀ n, V n)).prod E) ((ScBanach.const (V n)).prod (H.X n)) :=
      ⟨fun m => ((ContinuousLinearMap.proj n).comp (ContinuousLinearMap.fst ℝ (∀ n, V n) (E m))).prod ((H.ρ n m).comp (ContinuousLinearMap.snd ℝ (∀ n, V n) (E m))),
        fun m x => Prod.ext rfl ((H.ρ n).incl_comm m x.2)⟩
    have g1 := IsScSmooth.comp hd (isScDomain_famDom (hO n)) (h n) (r.isScSmooth hd) fun q hq => hq n (mem_univ n)
    have g2 := (((H.η' n).comp (((L n 0).comp (H.ρ n)).comp sn)).isScSmooth hd)
    have g3 := IsScSmooth.comp hd (isScDomain_univ _) ((H.η' n).isScSmooth (isScDomain_univ _)) g1 (mapsTo_univ _ _)
    refine (g3.sub hd g2).congr hd fun q _ => ?_
    exact (map_sub (H.η' n 0) _ _).symm
  refine (((D.comp sn).isScSmooth hd).add hd (IsScSmooth.finsetSum hd Finset.univ fun n _ => t1 n)).congr hd fun q _ => ?_
  rw [← opAt_eq_op, opAt_apply]
  simp only [difAt, _root_.sub_apply, hL, Pi.zero_apply]
  rfl

end Op

end SFT.Fredholm
