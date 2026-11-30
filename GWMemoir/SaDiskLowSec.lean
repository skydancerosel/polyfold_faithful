import GWMemoir.SaDiskGenSec
import GWMemoir.SaDiskLowPair

/-!
# Lemma 3.17 for disks shrunk by less than 1 at a nodal point, on all of `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14 and 3.17
(pp. 69–74) and Theorem 2.57 (p. 58), at the constant map `u ≡ q` from two spheres joined at a
node (`twoSpheres`), on the sc-Banach space `H^{3,δ₀}_c(S, u*TQ)` (`secScN`).

The new disk structure shrinks the disks at the node by `h_x > 0` at `x` and by `h_y > 0` at
`y`, possibly `h_x ≠ h_y` and below 1.  The node pair of a tuple `v` in the new disks is read
from the section (`GWMemoir.sdlSH`): `sdlSH (P_k v) = sdgSh (P̃_k v)`, with
`P̃_k v = sdlM (P_k v) = (c, [μ_{h_x} r⁺], [μ_{h_y}(-·) r⁻])` the de-weighted node pair.  Its
`+` part is `η'' - c` on `s'' > 0`, because `μ_{h_x} β = 1` on `s ≥ h_x`.  For `h_x, h_y ≥ 1`
it is `sdgSh (P_k v)` (`GWMemoir.sdlSH_eq_sdgSh`).  The splicing core of the new disks over
`a''` is `SaKLow a'' = {v | π_{a''}(sdlSH (P_k v)) = sdlSH (P_k v) for all k}`.

**The construction of `η'`** (Memoir p. 74, from Theorem 2.57).  For every `k` the new node pair
is `η'_k = Φ(a'', P̃_k v)`, the solution of `⊕_{a''}(η'_k) = ⊕_a(P̃_k v) ∘ φ`,
`⊖_{a''}(η'_k) = 0`, `φ(s, t) = (s + h_x, t)` (`GWMemoir.Neck.Trans257.sdg257_theorem`), and

  `η'(a, v) = v + ∑_k L_k (U (η'_k - sdlSH (P_k v)))`   (`sdlTr`),

with `L_k` the reinsertion at the cut `σ = σ_sa + h_x + h_y + 1` and `U` the reading back in the
old coordinates (`GWMemoir.sdgUn`).

* **`memoir_lemma_3_17_node_low_scFull`** (Lemma 3.17 for this transition, on all of
  `H^{3,δ₀}_c`): for `h_x, h_y > 0`, `0 < |a| < ρ` and `v ∈ H^{3,δ₀}_c`, with `v' = η'(a, v)`,
  (0) `sdlSH (P_k v') = Φ(a'', P̃_k v)`: the new node pairs of `v'` are given by Theorem 2.57;
  (1) `v'` lies in the core `SaKLow a''` of the new disks;
  (2) `⊕_{a''}(sdlSH (P_k v')) = θ(⊕_a(P̃_k v))` (`θ` the shift `s ↦ s + h_x`);
  (3) `v'` agrees with `v` on the disc blocks and, as a section, on `s ≤ h_x` (resp. `s ≤ h_y`)
      in the necks;
  (4) uniqueness: a point of `H^{3,δ₀}_c` with (1)–(3) is `v'`;
  (5) the transition `(a, v) ↦ (α_h(a), η'(a, v))` is sc-smooth on `B_ρ ⊕ H^{3,δ₀}_c`.
* `memoir_lemma_3_17_node_low_scFull_uncond`: for every `J`, `q` and `h_x, h_y > 0` there are an
  atlas, gluing data and parameters `0 < |a| < ρ`, and all of this holds for every such `a`;
  `_uncond_half`: the same at `h_x = 1/2`, `h_y = 1`.

On the reading.  With the shifted pair `sdgSh (P_k v)` as the node pair of the new disks, (0) and
(3) together ask, for `0 < h_x < 1`, that the remainder of `v' - v` at `x` be the constant
`c - c''` on `s > h_x` and `(c - c'')β` on `s ≤ h_x`; a map in `H^{3,δ₀}` with both properties
exists only when `c'' = c`.  With the reading `sdlSH` both ask for `(c - c'')β`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck Trans257

/-! ## 1. The cut and the parameter disk -/

section Cut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hG : GlueCharts A)
  {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy)

include hx0 hy0 in
lemma sdlSig_one : 1 ≤ sdgSig hG hx hy := by
  have := saSig_one hG; simp only [sdgSig]; linarith

include hx0 hy0 in
lemma sdlSig_nonneg : 0 ≤ sdgSig hG hx hy := by linarith [sdlSig_one hG hx0 hy0]

include hx0 hy0 in
lemma sdlSig_far (j : Fin A.nn) : glSigma hG + 1 ≤ sdgSig hG hx hy + A.s0 j := by
  have := saSig_far hG j; simp only [sdgSig]; linarith

include hy0 in
lemma sdlSig_x : hx + 1 ≤ sdgSig hG hx hy := by
  have := saSig_one hG; simp only [sdgSig]; linarith

include hx0 in
lemma sdlSig_y : hy + 1 ≤ sdgSig hG hx hy := by
  have := saSig_one hG; simp only [sdgSig]; linarith

include hx0 hy0 in
lemma sdlRho_pos : 0 < sdgRho hG hx hy :=
  lt_min (h257_ρ_pos (by linarith)) (glSmall_pos _)

end Cut

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PK" => saPairOp J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "Ep" => Neck.scPair δ h0 hmono

/-- **`L_k` at the cut `σ`** (`sdgSig`), as an sc-operator `E → H^{3,δ₀}_c`. -/
def sdlInsOp (k : Fin (Module.finrank ℝ E)) : ScOperator Ep SE where
  lvl m := (saIns A δ h0 hmono (sdlSig_nonneg hG hx0 hy0) m k).codRestrict
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m) fun v => by
      rw [ScBanach.mem_levelSub, toBase_saIns]
      exact saIns_mem_sectionSpace (sdlSig_nonneg hG hx0 hy0) k hG (glSigma_spec hG)
        (sdlSig_far hG hx0 hy0) (sdlSig_one hG hx0 hy0) _
  incl_comm m v := Subtype.ext (saIns_incl δ h0 hmono (sdlSig_nonneg hG hx0 hy0) k m v)

local notation "LG" => sdlInsOp J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0
local notation "SH" => sdlSH δ h0 hmono hx0 hy0
local notation "MM" => sdlM δ h0 hmono hx0 hy0
local notation "UN" => sdgUn δ h0 hmono (hx := hx) (hy := hy)

lemma sdlInsOp_val (k : Fin (Module.finrank ℝ E)) (x : Ep 0) :
    (LG k 0 x).1 = saIns A δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k x := rfl

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The new node pair** `η'_k = Φ(a'', ξ)` of Theorem 2.57 (`sdg257_data`). -/
def sdlΦ (a : ℂ) (ξ : Ep 0) : Ep 0 :=
  tr257_Φ δ h0 hmono hβ hβ (sdg257_data hx0.le hy0.le) ((a, (0 : ℝ)), ξ)

/-- **The transition** `(a, v) ↦ (α_h(a), v + ∑_k L_k (U (Φ(α_h(a), P̃_k v) - sdlSH (P_k v))))`. -/
def sdlTr (p : (linFamDom SE) 0) : (linFamDom SE) 0 :=
  (sdgκ hx hy p.1, p.2 + ∑ k, LG k 0 (UN 0 (sdlΦ δ h0 hmono hx0 hy0 hβ (sdgκ hx hy p.1)
    (MM 0 (PK k 0 p.2)) - SH 0 (PK k 0 p.2))))

variable (A) in
/-- **The splicing core of the new disks over `a''`**: `π_{a''}` is the identity on every node
pair read in the new disks. -/
def SaKLow (a : ℂ) (v : (blocks A δ h0 hmono) 0) : Prop :=
  ∀ k, piSc δ h0 hmono hβ (a, SH 0 (saPair δ h0 hmono k v)) = SH 0 (saPair δ h0 hmono k v)

/-! ## 2. The parameters -/

section Param

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hx hy)

include hx0 hy0 in
lemma sdl_h : 0 ≤ (hx + hy) / 2 := by linarith

include hx0 hy0 ha0 hρ in
lemma sdl_mem_a : a ≠ 0 ∧ ‖a‖ < 1 / 2 := sa_mem_a (sdl_h hx0 hy0) ha0 (sdg_ρ hG hρ)

include hx0 hy0 ha0 hρ in
lemma sdl_mem_κ : sdgκ hx hy a ≠ 0 ∧ ‖sdgκ hx hy a‖ < 1 / 2 :=
  sa_mem_α (sdl_h hx0 hy0) ha0 (sdg_ρ hG hρ)

include hx0 hy0 ha0 hρ in
lemma sdl_len : glLength a = glLength (sdgκ hx hy a) + hx + hy := by
  rw [lem314_len (sdl_h hx0 hy0) ha0 (sdg_ρ hG hρ)]; ring

include hx0 hy0 ha0 hρ in
lemma sdl_twist : glTwist a = glTwist (sdgκ hx hy a) :=
  (sa_twist (sdl_h hx0 hy0) ha0 (sdg_ρ hG hρ)).symm

include hx0 hy0 hρ in
lemma sdl_Aκ : h257_A ((hx + hy) / 2) (sdgκ hx hy a) = a :=
  h257_A_α (sdl_h hx0 hy0) (h257_ok_of_le (sdl_h hx0 hy0) (sdg_ρ hG hρ).le)

include hx0 hy0 ha0 hρ in
/-- `R(a'')/2 ≥ σ + 2`: the new neck is long beyond the cut. -/
lemma sdl_lenbig : sdgSig hG hx hy + 2 ≤ glLength (sdgκ hx hy a) / 2 := by
  have h1 := lt_glLength ha0 (lt_of_lt_of_le hρ (min_le_right _ _))
  have h2 := sdl_len hG hx0 hy0 ha0 hρ
  linarith

include hx0 hy0 ha0 hρ in
lemma sdl_hR : glLength (sdgκ hx hy a) + hx ≤ glLength a := by
  have := sdl_len hG hx0 hy0 ha0 hρ; linarith

end Param

/-! ## 3. Lemma 3.17 -/

section Lemma

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hx hy)

include hx0 hy0 ha0 hρ in
/-- `η'_k = Φ(α_h(a), ξ)` solves the equations of Theorem 2.57 over `a'' = α_h(a)`, with the old
parameter `A_h(a'') = a`. -/
lemma sdl_solves (ξ : Ep 0) :
    tr257_Solves δ h0 hmono hβ hβ (sdgκ hx hy a) a (Neck.shT (-hx) 0)
      (tr257_cylMap fun z => z - (hy : ℂ)) ξ (sdlΦ δ h0 hmono hx0 hy0 hβ (sdgκ hx hy a) ξ) := by
  have hq : (((sdgκ hx hy a, (0 : ℝ)), ξ) : ((ScBanach.const (ℂ × ℝ)).prod Ep) 0) ∈
      famDom Ep (sdg257_data hx0.le hy0.le).dom :=
    ⟨(sdl_mem_κ hG hx0 hy0 ha0 hρ).2, mem_univ _⟩
  have := sdg257_solves hx0.le hy0.le δ h0 hmono hβ hβ hq
  have eb : (sdg257_data hx0.le hy0.le).b (sdgκ hx hy a, (0 : ℝ)) = a := sdl_Aκ hG hx0 hy0 hρ
  rw [eb] at this
  change tr257_Solves δ h0 hmono hβ hβ (sdgκ hx hy a) a
    (tr257_cylMap fun z => z + (hx : ℂ)) (tr257_cylMap fun z => z - (hy : ℂ)) ξ _ at this
  rw [sdg_fp] at this
  exact this

/-- The node pair of the reinsertion `L_k`. -/
lemma sdl_pair_ins (k k1 : Fin (Module.finrank ℝ E)) (x : Ep 0) :
    PK k 0 (LG k1 0 x) = if k1 = k then sdgNI δ h0 hmono (sdlSig_nonneg hG hx0 hy0) x else 0 := by
  rw [saPairOp_apply, sdlInsOp_val]
  by_cases hk : k1 = k
  · subst hk; rw [if_pos rfl]; exact nodePairE_saIns_self δ h0 hmono _ 0 k1 x
  · rw [if_neg hk]
    exact nodePairE_saIns_other δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k1 (Ne.symm hk) x

include hx0 hy0 ha0 hρ in
/-- **(0) The new node pairs of `η'(a, v)` are the solutions of Theorem 2.57**:
`sdlSH (P_k η'(a, v)) = Φ(α_h(a), P̃_k v)`. -/
theorem sdl_tr_pair (v : SE 0) (k : Fin (Module.finrank ℝ E)) :
    SH 0 (PK k 0 (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2) =
      sdlΦ δ h0 hmono hx0 hy0 hβ (sdgκ hx hy a) (MM 0 (PK k 0 v)) := by
  set ξ0 := PK k 0 v with hξ0d
  set η := sdlΦ δ h0 hmono hx0 hy0 hβ (sdgκ hx hy a) (MM 0 ξ0) with hηd
  set w : Fin (Module.finrank ℝ E) → Ep 0 := fun k1 => UN 0 (sdlΦ δ h0 hmono hx0 hy0 hβ
    (sdgκ hx hy a) (MM 0 (PK k1 0 v)) - SH 0 (PK k1 0 v)) with hw
  have e1 : PK k 0 (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2 =
      ξ0 + sdgNI δ h0 hmono (sdlSig_nonneg hG hx0 hy0) (w k) := by
    change PK k 0 (v + ∑ k1, LG k1 0 (w k1)) = _
    rw [map_add, map_sum]
    simp only [sdl_pair_ins, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  rw [e1, map_add]
  obtain ⟨u1, hu1⟩ : ∃ u, qP δ h0 hmono 0 u = (MM 0 ξ0).2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨u2, hu2⟩ : ∃ u, qN δ h0 hmono 0 u = (MM 0 ξ0).2.2 := Submodule.mkQ_surjective _ _
  obtain ⟨u3, hu3⟩ : ∃ u, qP δ h0 hmono 0 u = η.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨u4, hu4⟩ : ∃ u, qN δ h0 hmono 0 u = η.2.2 := Submodule.mkQ_surjective _ _
  have hξ : MM 0 ξ0 = ((MM 0 ξ0).1, qP δ h0 hmono 0 u1, qN δ h0 hmono 0 u2) :=
    Prod.ext rfl (Prod.ext hu1.symm hu2.symm)
  have hη : η = (η.1, qP δ h0 hmono 0 u3, qN δ h0 hmono 0 u4) :=
    Prod.ext rfl (Prod.ext hu3.symm hu4.symm)
  have hz : η - SH 0 ξ0 = (η.1 - (MM 0 ξ0).1, qP δ h0 hmono 0 (u3 - shH (-hx) 0 u1),
      qN δ h0 hmono 0 (u4 - shH hy 0 u2)) := by
    rw [sdlSH_apply, sdgSh_apply]
    conv_lhs => rw [hη, hξ]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact (map_sub (qP δ h0 hmono 0) u3 (shH (-hx) 0 u1)).symm
    · exact (map_sub (qN δ h0 hmono 0) u4 (shH hy 0 u2)).symm
  have hS := sdl_solves δ h0 hmono hG hx0 hy0 hβ ha0 hρ (MM 0 ξ0)
  have hm := sdl_mem_a hG hx0 hy0 ha0 hρ
  have hm' := sdl_mem_κ hG hx0 hy0 ha0 hρ
  have hlen := sdl_len hG hx0 hy0 ha0 hρ
  have htw := sdl_twist hG hx0 hy0 ha0 hρ
  have hbig := sdl_lenbig hG hx0 hy0 ha0 hρ
  have hσx := sdlSig_x hG hy0 (hx := hx)
  have hσy := sdlSig_y hG hx0 (hy := hy)
  have hP := sdg_condP hβ hx0.le hm'.1 hm'.2 hm.1 hm.2 hlen hS
    (S := sdgSig hG hx hy + 1 - hx) (by linarith) (by linarith) hξ hη
  have hN := sdg_condN hβ hx0.le hy0.le hm'.1 hm'.2 hm.1 hm.2 hlen htw hS
    (S := sdgSig hG hx hy + 1 - hy) (by linarith) (by linarith) hξ hη
  have hex := sdl_exact (δ := δ) (h0 := h0) (hmono := hmono) hx0 hy0 hσx hσy
    (e := η.1 - (MM 0 ξ0).1) (u3 - shH (-hx) 0 u1) (u4 - shH hy 0 u2) hP hN
  have hw' : w k = UN 0 (η.1 - (MM 0 ξ0).1, qP δ h0 hmono 0 (u3 - shH (-hx) 0 u1),
      qN δ h0 hmono 0 (u4 - shH hy 0 u2)) := by
    simp only [hw]; rw [← hz]
  rw [hw', hex, ← hz]
  abel

include hx0 hy0 ha0 hρ in
/-- **(1) `η'(a, v)` lies in the core of the new disks over `α_h(a)`.** -/
theorem sdl_tr_core (v : SE 0) :
    SaKLow A δ h0 hmono hx0 hy0 hβ (sdgκ hx hy a)
      (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2.1 := by
  intro k
  have hm := sdl_mem_a hG hx0 hy0 ha0 hρ
  have hm' := sdl_mem_κ hG hx0 hy0 ha0 hρ
  change piSc δ h0 hmono hβ (sdgκ hx hy a,
      SH 0 (PK k 0 (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2)) =
    SH 0 (PK k 0 (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2)
  rw [sdl_tr_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ, piSc_of_mem hβ hm']
  exact (piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).2
    (sdg_anti hβ hm'.1 hm'.2 hm.1 hm.2 (sdl_solves δ h0 hmono hG hx0 hy0 hβ ha0 hρ _))

include hx0 hy0 ha0 hρ in
/-- **(2) `glued' = glued ∘ θ`**: the glued part over `α_h(a)` of the new node pair of
`η'(a, v)` is the glued part over `a` of the de-weighted node pair of `v`, read on `Z_{a''}`
through `s ↦ s + h_x`. -/
theorem sdl_tr_glue (v : SE 0) (k : Fin (Module.finrank ℝ E)) :
    (Phi δ h0 hmono hβ (two_le_glLength (sdl_mem_κ hG hx0 hy0 ha0 hρ).1
        (sdl_mem_κ hG hx0 hy0 ha0 hρ).2) (glTwist (sdgκ hx hy a)) 0
        (SH 0 (PK k 0 (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2))).1 =
      saShZ δ h0 hmono hx0.le 0 (sdl_hR hG hx0 hy0 ha0 hρ)
        (Phi δ h0 hmono hβ (two_le_glLength ha0 (sdl_mem_a hG hx0 hy0 ha0 hρ).2) (glTwist a) 0
          (MM 0 (PK k 0 v))).1 := by
  have hm := sdl_mem_a hG hx0 hy0 ha0 hρ
  have hm' := sdl_mem_κ hG hx0 hy0 ha0 hρ
  rw [sdl_tr_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ]
  exact sdg_glue hβ hx0.le hm'.1 hm'.2 hm.1 hm.2
    (sdl_solves δ h0 hmono hG hx0 hy0 hβ ha0 hρ _) _

end Lemma

variable (A) in
/-- **`w` agrees with `v` off the new disks**: on the neck blocks at `x` (resp. `y`), the
difference `w - v`, a constant `d` and a remainder `r`, has `r + d (β - χ_σ) = 0` on `s ≤ h_x`
(resp. `s ≤ h_y`), i.e. the section it represents vanishes there. -/
def SdlNear (v w : (blocks A δ h0 hmono) 0) : Prop :=
  ∀ k, Van (Iic hx) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0) ((w - v).2 (glNodeX A, k)))) ∧
    Van (Iic hy) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0) ((w - v).2 (glNodeY A, k))))

section Lemma2

lemma sdl_tr_sub (p : (linFamDom SE) 0) :
    (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ p).2.1 - p.2.1 =
      ∑ k, saIns A δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k
        (UN 0 (sdlΦ δ h0 hmono hx0 hy0 hβ (sdgκ hx hy p.1) (MM 0 (PK k 0 p.2)) -
          SH 0 (PK k 0 p.2))) := by
  let ι : SE 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL
  change ι (p.2 + ∑ k, LG k 0 _) - ι p.2 = _
  rw [map_add, map_sum, add_sub_cancel_left]
  rfl

/-- The neck block at `(j, k)` of a sum of reinsertions. -/
lemma sdl_sum_blk (x : Fin (Module.finrank ℝ E) → Ep 0) (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E)) :
    (∑ k1, saIns A δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k1 (x k1)).2 (j, k) =
      (saIns A δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k (x k)).2 (j, k) := by
  change sdgBlk δ h0 hmono (j, k)
      (∑ k1, saIns A δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k1 (x k1)) =
    sdgBlk δ h0 hmono (j, k) (saIns A δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k (x k))
  rw [map_sum]
  refine Finset.sum_eq_single k (fun k1 _ hk1 => ?_) (fun h => absurd (Finset.mem_univ k) h)
  exact saIns_other δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k1 (fun h => hk1 h.1.symm) _

/-- **(3) `η'(a, v)` agrees with `v` on the disc blocks and off the new disks.** -/
theorem sdl_tr_near (p : (linFamDom SE) 0) :
    (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ p).2.1.1 = p.2.1.1 ∧
      SdlNear A δ h0 hmono hG hx0 hy0 p.2.1
        (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ p).2.1 := by
  have e := sdl_tr_sub J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ p
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · have e1 := congrArg (sdgDisc δ h0 hmono) e
    rw [map_sub, map_sum] at e1
    have e2 : ∀ k1, sdgDisc δ h0 hmono (saIns A δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k1
        (UN 0 (sdlΦ δ h0 hmono hx0 hy0 hβ (sdgκ hx hy p.1) (MM 0 (PK k1 0 p.2)) -
          SH 0 (PK k1 0 p.2)))) = 0 := fun k1 =>
      saIns_fst δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k1 _
    simp only [e2, Finset.sum_const_zero] at e1
    exact sub_eq_zero.1 e1
  · rw [e, sdl_sum_blk δ h0 hmono hG hx0 hy0, saIns_x, saLamX_apply]
    have : ∀ (d : ℝ) (w : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)),
        sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0)
          (d, w - d • saEP δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0) = w := fun d w => by
      simp only [sdgSec]; abel
    erw [this]
    exact fun_mono_van (van_saLX δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 _) (Iic_subset_Iic.2 (by
      linarith [sdlSig_x hG hy0 (hx := hx)]))
  · rw [e, sdl_sum_blk δ h0 hmono hG hx0 hy0, saIns_y, saLamY_apply]
    have : ∀ (d : ℝ) (w : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)),
        sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0)
          (d, w - d • saEP δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0) = w := fun d w => by
      simp only [sdgSec]; abel
    erw [this]
    exact fun_mono_van (van_saLY δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 _) (Iic_subset_Iic.2 (by
      linarith [sdlSig_y hG hx0 (hy := hy)]))

end Lemma2

section Lemma3

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hx hy)

include hx0 hy0 ha0 hρ in
/-- **(4) Uniqueness**: a point `w` of `H^{3,δ₀}_c` in the core of the new disks over `α_h(a)`,
with the glued part `θ(⊕_a(P̃_k v))` over `α_h(a)`, equal to `v` on the disc blocks and off the
new disks, is `η'(a, v)`. -/
theorem sdl_tr_unique (v w : SE 0) (hK : SaKLow A δ h0 hmono hx0 hy0 hβ (sdgκ hx hy a) w.1)
    (hglue : ∀ k, (Phi δ h0 hmono hβ (two_le_glLength (sdl_mem_κ hG hx0 hy0 ha0 hρ).1
        (sdl_mem_κ hG hx0 hy0 ha0 hρ).2) (glTwist (sdgκ hx hy a)) 0 (SH 0 (PK k 0 w))).1 =
      saShZ δ h0 hmono hx0.le 0 (sdl_hR hG hx0 hy0 ha0 hρ)
        (Phi δ h0 hmono hβ (two_le_glLength ha0 (sdl_mem_a hG hx0 hy0 ha0 hρ).2) (glTwist a) 0
          (MM 0 (PK k 0 v))).1)
    (hdisc : w.1.1 = v.1.1) (hnear : SdlNear A δ h0 hmono hG hx0 hy0 v.1 w.1) :
    w = (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2 := by
  set v' := (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2 with hv'
  have hm' := sdl_mem_κ hG hx0 hy0 ha0 hρ
  have hK' := sdl_tr_core J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ v
  obtain ⟨hd', hn'⟩ := sdl_tr_near J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)
  have hpair : ∀ k, SH 0 (PK k 0 w) = SH 0 (PK k 0 v') := fun k => by
    have h1 := hK k
    have h2 := hK' k
    change piSc δ h0 hmono hβ (sdgκ hx hy a, SH 0 (PK k 0 w)) = SH 0 (PK k 0 w) at h1
    change piSc δ h0 hmono hβ (sdgκ hx hy a, SH 0 (PK k 0 v')) = SH 0 (PK k 0 v') at h2
    rw [piSc_of_mem hβ hm'] at h1 h2
    exact piLvl_eq_of_glue hβ _ _ h1 h2 ((hglue k).trans
      (sdl_tr_glue J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ v k).symm)
  have hX : ∀ k, w.1.2 (glNodeX A, k) = v'.1.2 (glNodeX A, k) := fun k => by
    have e := hpair k
    rw [sdlSH_apply, sdlSH_apply, sdgSh_apply, sdgSh_apply] at e
    have ec' := congrArg Prod.fst e
    have ep' := congrArg (fun x => x.2.1) e
    have ec : (w.1.2 (glNodeX A, k)).1 = (v'.1.2 (glNodeX A, k)).1 := ec'
    have ep : saShP δ h0 hmono hx0.le 0 ((LP δ h0 hmono 0).mkQ
        (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) (w.1.2 (glNodeX A, k)).2)) =
        saShP δ h0 hmono hx0.le 0 ((LP δ h0 hmono 0).mkQ
          (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) (v'.1.2 (glNodeX A, k)).2)) := ep'
    have hfar := sdl_van_of_sdlMP (δ := δ) (h0 := h0) (hmono := hmono) hx0 ep
    have es : sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0) ((w.1 - v.1).2 (glNodeX A, k)) -
        sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0) ((v'.1 - v.1).2 (glNodeX A, k)) =
        (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (w.1.2 (glNodeX A, k)).2) -
          (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (v'.1.2 (glNodeX A, k)).2) :=
      sdgSec_sub δ h0 hmono _ _ _ _ ec
    have hn : Van (Iic hx) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        ((show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (w.1.2 (glNodeX A, k)).2) -
          (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (v'.1.2 (glNodeX A, k)).2))) := by
      rw [← es, map_sub]; exact fun_sub_van (hnear k).1 (hn' k).1
    exact Prod.ext ec (sub_eq_zero.1 (sa_eq_of_van (δ := δ) (h0 := h0) (hmono := hmono) hn hfar))
  have hY : ∀ k, w.1.2 (glNodeY A, k) = v'.1.2 (glNodeY A, k) := fun k => by
    have e := hpair k
    rw [sdlSH_apply, sdlSH_apply, sdgSh_apply, sdgSh_apply] at e
    have ec' := congrArg Prod.fst e
    have ep' := congrArg (fun x => x.2.2) e
    have ec0 : (w.1.2 (glNodeX A, k)).1 = (v'.1.2 (glNodeX A, k)).1 := ec'
    have ec : (w.1.2 (glNodeY A, k)).1 = (v'.1.2 (glNodeY A, k)).1 := by
      rw [sa_const_eq w.2 k, sa_const_eq v'.2 k]; exact ec0
    have ep : saShN δ h0 hmono hy0.le 0 ((LN δ h0 hmono 0).mkQ
        (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0))
          (reflH 0 0 (w.1.2 (glNodeY A, k)).2))) =
        saShN δ h0 hmono hy0.le 0 ((LN δ h0 hmono 0).mkQ
          (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0))
            (reflH 0 0 (v'.1.2 (glNodeY A, k)).2))) := ep'
    have hfar := sdl_van_of_sdlMN (δ := δ) (h0 := h0) (hmono := hmono) hy0 ep
    have es : sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0) ((w.1 - v.1).2 (glNodeY A, k)) -
        sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0) ((v'.1 - v.1).2 (glNodeY A, k)) =
        (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (w.1.2 (glNodeY A, k)).2) -
          (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (v'.1.2 (glNodeY A, k)).2) :=
      sdgSec_sub δ h0 hmono _ _ _ _ ec
    have hn : Van (Iic hy) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        ((show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (w.1.2 (glNodeY A, k)).2) -
          (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (v'.1.2 (glNodeY A, k)).2))) := by
      rw [← es, map_sub]; exact fun_sub_van (hnear k).2 (hn' k).2
    exact Prod.ext ec (sub_eq_zero.1 (sa_eq_of_van (δ := δ) (h0 := h0) (hmono := hmono) hn hfar))
  refine Subtype.ext (Prod.ext (hdisc.trans hd'.symm) (funext fun jk => ?_))
  obtain ⟨j, k⟩ := jk
  rcases sa_neck_cases hG j with rfl | rfl
  · exact hX k
  · exact hY k

end Lemma3

/-- **(5) The transition `(a, v) ↦ (α_h(a), η'(a, v))` is sc-smooth** on `B_ρ ⊕ H^{3,δ₀}_c`. -/
theorem sdl_isScSmooth_tr :
    IsScSmooth (linFamU SE (sdgRho hG hx hy))
      (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) := by
  have hU : IsScDomain (linFamDom SE) (linFamU SE (sdgRho hG hx hy)) := isScDomain_linFamU
  have hB : IsScDomain (ScBanach.const ℂ) {a : ℂ | ‖a‖ < sdgRho hG hx hy} := by
    have := (isScDomain_univ (ScBanach.const ℂ)).inter_isOpen
      (isOpen_lt continuous_norm continuous_const : IsOpen {a : ℂ | ‖a‖ < sdgRho hG hx hy})
    rwa [univ_inter] at this
  have hκs : ContDiffOn ℝ ∞ (sdgκ hx hy) {a : ℂ | ‖a‖ < sdgRho hG hx hy} :=
    (h257_contDiffOn_α (sdl_h hx0 hy0)).mono fun a ha =>
      lt_of_lt_of_le ha (sdgRho_le_ρ hG)
  have hfst : IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 => p.1 :=
    ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU
  have hκ1 := IsScSmooth.comp (E := linFamDom SE) (F := ScBanach.const ℂ)
    (G := ScBanach.const ℂ) (U := linFamU SE (sdgRho hG hx hy))
    (V := {a : ℂ | ‖a‖ < sdgRho hG hx hy})
    (g := fun a : (ScBanach.const ℂ) 0 => (sdgκ hx hy a : (ScBanach.const ℂ) 0))
    (f := fun p : (linFamDom SE) 0 => p.1) hU hB
    (isScSmooth_of_contDiffOn_const_finiteDim hB hκs) hfst fun p hp => hp
  have hκ2 := IsScSmooth.comp (E := linFamDom SE) (F := ScBanach.const ℂ)
    (G := ScBanach.const (ℂ × ℝ)) (U := linFamU SE (sdgRho hG hx hy))
    (V := {a : ℂ | ‖a‖ < sdgRho hG hx hy})
    (g := fun a : (ScBanach.const ℂ) 0 => ((sdgκ hx hy a, (0 : ℝ)) : (ScBanach.const (ℂ × ℝ)) 0))
    (f := fun p : (linFamDom SE) 0 => p.1) hU hB
    (isScSmooth_of_contDiffOn_const_finiteDim hB (hκs.prodMk contDiffOn_const)) hfst
    fun p hp => hp
  have hT := sdg257_theorem hx0.le hy0.le δ h0 hmono hβ hβ hδ0
  unfold MemoirTheorem257 at hT
  have hV := isScDomain_famDom (X := Ep) (sdg257_data hx0.le hy0.le).isOpen_dom
  have hk : ∀ k, IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 =>
      LG k 0 (UN 0 (sdlΦ δ h0 hmono hx0 hy0 hβ (sdgκ hx hy p.1) (MM 0 (PK k 0 p.2)) -
        SH 0 (PK k 0 p.2))) := fun k => by
    have hP : IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 =>
        MM 0 (PK k 0 p.2) :=
      (((MM).comp (PK k)).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
    have hY := hκ2.scPair hU hP
    have hΦ := hT.comp hU hV hY fun p hp => by
      refine ⟨?_, mem_univ _⟩
      change ‖sdgκ hx hy p.1‖ < 1 / 2
      exact lem314_norm_α (sdl_h hx0 hy0) (lt_of_lt_of_le hp (sdgRho_le_ρ hG))
    have hSH : IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 =>
        SH 0 (PK k 0 p.2) :=
      (((SH).comp (PK k)).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
    have hsub := hΦ.sub hU hSH
    have hun := ((UN).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hsub
      (mapsTo_univ _ _)
    exact ((LG k).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hun
      (mapsTo_univ _ _)
  have hid : IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU
  exact (hκ1.scPair hU (hid.add hU (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k))).congr
    hU fun p _ => rfl

section Bundle

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hx hy)

include J hsm G hA hδ hδ0 hx0 hy0 hβ ha0 hρ in
/-- The statement of Lemma 3.17 for the disks shrunk by `h_x, h_y > 0` at the two nodal points,
on all of `H^{3,δ₀}_c`: items (0)–(5) of `memoir_lemma_3_17_node_low_scFull`. -/
def SaLem317Low : Prop :=
    (∀ (v : SE 0) k,
      SH 0 (PK k 0 (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2) =
        sdlΦ δ h0 hmono hx0 hy0 hβ (sdgκ hx hy a) (MM 0 (PK k 0 v)) ∧
      tr257_Solves δ h0 hmono hβ hβ (sdgκ hx hy a) a (Neck.shT (-hx) 0)
        (tr257_cylMap fun z => z - (hy : ℂ)) (MM 0 (PK k 0 v))
        (SH 0 (PK k 0 (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2))) ∧
    (∀ v : SE 0, SaKLow A δ h0 hmono hx0 hy0 hβ (sdgκ hx hy a)
      (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2.1) ∧
    (∀ (v : SE 0) k, (Phi δ h0 hmono hβ (two_le_glLength (sdl_mem_κ hG hx0 hy0 ha0 hρ).1
        (sdl_mem_κ hG hx0 hy0 ha0 hρ).2) (glTwist (sdgκ hx hy a)) 0
        (SH 0 (PK k 0 (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2))).1 =
      saShZ δ h0 hmono hx0.le 0 (sdl_hR hG hx0 hy0 ha0 hρ)
        (Phi δ h0 hmono hβ (two_le_glLength ha0 (sdl_mem_a hG hx0 hy0 ha0 hρ).2) (glTwist a) 0
          (MM 0 (PK k 0 v))).1) ∧
    (∀ v : SE 0, (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2.1.1 = v.1.1 ∧
      SdlNear A δ h0 hmono hG hx0 hy0 v.1
        (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2.1) ∧
    (∀ v w : SE 0, SaKLow A δ h0 hmono hx0 hy0 hβ (sdgκ hx hy a) w.1 →
      (∀ k, (Phi δ h0 hmono hβ (two_le_glLength (sdl_mem_κ hG hx0 hy0 ha0 hρ).1
          (sdl_mem_κ hG hx0 hy0 ha0 hρ).2) (glTwist (sdgκ hx hy a)) 0 (SH 0 (PK k 0 w))).1 =
        saShZ δ h0 hmono hx0.le 0 (sdl_hR hG hx0 hy0 ha0 hρ)
          (Phi δ h0 hmono hβ (two_le_glLength ha0 (sdl_mem_a hG hx0 hy0 ha0 hρ).2) (glTwist a) 0
            (MM 0 (PK k 0 v))).1) →
      w.1.1 = v.1.1 → SdlNear A δ h0 hmono hG hx0 hy0 v.1 w.1 →
      w = (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2) ∧
    IsScSmooth (linFamU SE (sdgRho hG hx hy)) (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ)

include ha0 hρ in
/-- **Lemma 3.17 for disks shrunk by `h_x, h_y > 0` at the two nodal points, on all of
`H^{3,δ₀}_c`** (Memoir Lemma 3.17, pp. 72–74, with `η'` from Theorem 2.57): for `h_x, h_y > 0`,
`0 < |a| < ρ`, `a'' = α_h(a)` with `h = (h_x + h_y)/2`, and `v' = η'(a, v)` (`sdlTr`),
(0) the new node pairs `sdlSH (P_k v')` are `Φ(a'', P̃_k v)` and solve the equations of
Theorem 2.57; (1) `v'` lies in the core of the new disks over `a''`; (2) `glued' = glued ∘ θ`;
(3) `v'` equals `v` on the disc blocks and, as a section, on `s ≤ h_x` and `s ≤ h_y` in the
necks; (4) a point of `H^{3,δ₀}_c` with (1)–(3) is `v'`; (5) the transition `(a, v) ↦ (a'', v')`
is sc-smooth on `B_ρ ⊕ H^{3,δ₀}_c`. -/
theorem memoir_lemma_3_17_node_low_scFull :
    SaLem317Low J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ := by
  refine ⟨fun v k => ⟨sdl_tr_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ v k, ?_⟩,
    sdl_tr_core J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ,
    sdl_tr_glue J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ,
    fun v => sdl_tr_near J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v),
    fun v w hK hgl hd hn =>
      sdl_tr_unique J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ v w hK hgl hd hn,
    sdl_isScSmooth_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ⟩
  rw [sdl_tr_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ v k]
  exact sdl_solves δ h0 hmono hG hx0 hy0 hβ ha0 hρ _

end Bundle

end Main

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Witness for the hypotheses of `memoir_lemma_3_17_node_low_scFull`**: for every `J`, `q`
and `h_x, h_y > 0`, with the weights `δ_m = π - 1/(m+2)` and the standard cut-off, there are an
atlas with the standard neck charts and gluing data, and parameters `0 < |a| < ρ`; for all such
`a` the six items of the lemma hold. -/
theorem memoir_lemma_3_17_node_low_scFull_uncond (J : AlmostComplexStructure E Q) (q : Q)
    {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A),
      (∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < sdgRho hG hx hy) ∧
      ∀ (a : ℂ) (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hx hy),
        SaLem317Low J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx0 hy0 isCutoff_stdCutoff ha0 hρ := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  refine ⟨A, hsm, G, hA, hG, ?_, fun a ha0 hρ => ?_⟩
  · have hpos := sdlRho_pos hG hx0 hy0
    refine ⟨((sdgRho hG hx hy / 2 : ℝ) : ℂ), ?_, ?_⟩
    · exact_mod_cast (half_pos hpos).ne'
    · rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hpos).le]
      exact half_lt_self hpos
  · exact memoir_lemma_3_17_node_low_scFull J hsm G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hx0 hy0
      isCutoff_stdCutoff ha0 hρ

/-- **A shift below 1, unequal at the two nodal points**:
`memoir_lemma_3_17_node_low_scFull_uncond` at `h_x = 1/2 ≠ 1 = h_y`. -/
theorem memoir_lemma_3_17_node_low_scFull_uncond_half (J : AlmostComplexStructure E Q)
    (q : Q) :
    (1 / 2 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≠ 1 ∧
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A),
      (∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < sdgRho hG (1 / 2) 1) ∧
      ∀ (a : ℂ) (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG (1 / 2) 1),
        SaLem317Low J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG (by norm_num : (0 : ℝ) < 1 / 2) one_pos
          isCutoff_stdCutoff ha0 hρ :=
  ⟨by norm_num, by norm_num, memoir_lemma_3_17_node_low_scFull_uncond J q (by norm_num) one_pos⟩

end Witness

end GWMemoir
