import GWMemoir.Torus4GlobZ2
import GWMemoir.Torus4GlobS2

/-!
# The nodal charts of one splitting over `a = 0`, for a common-atlas family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 (Theorems 3.13 and
3.22, pp. 70–74), for the family `t4zFam c₀ qs` of nodal charts of `GWMemoir.Torus4Glob` moved
from one datum `c₀` to the points `q_j` (`GWMemoir.Torus4GlobZ1`).

Between two nodal charts `(s, j)`, `(s, j')` of one splitting every transition is a translation
`τ_e(a, v) = (a, v + e)` with `π(φ_{q_{j'}}(q_{j'}) + e) = π(φ_{q_j}(q_j))`
(`t4z_iso_transl`), an sc-diffeomorphism (`t4zTau_isScDiffeoOn`) preserving the objects
(`t4zTau_obj`); and the constant `e` is the same for all transitions (`t4z_transl_unique`: the
lattice is discrete and the sections are small).

* **`t4z_sameZero`**: `T4gSameZero s j j'` for every `s, j, j'` (in fact the local transition
  property of `(Ψ_{s,j}, Ψ_{s,j'})` at every element, `t4z_localTrans_same`).
* `T4gNodeProperZeroSame`, `T4gNodeProperZeroSm`: the two parts of `T4gNodeProperZero`;
  `t4g_nodeProperZero_of`.
* **`t4z_properZeroSame`**: properness near the nodal points for the charts of one splitting,
  with `U = {‖v‖ < (‖v₀‖ + r)/2}`: the sources are the translates by `-e` of the targets, and the
  limit stays in the ball.
* **`t4z_hL_of_charts`**, **`t4z_theorem_3_22_of_charts`**,
  **`memoir_polyfold_structure_torus4_glob_fam`** (and `_loc`): the global assembly for a
  common-atlas family, from `T4gNodeSmSc` (or its local form), `T4gSmRel` for `s = 1, 2`, and
  properness near the nodal points for the smooth chart, `T4gNodeProperZeroSm`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The translation constant is unique -/

section Uniq

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {c₀ : T4gNode L} {q₁ q₂ : TorusQ L}

local notation "O₁" => t4gOQ L hsq (c₀.t4zMove L q₁)
local notation "O₂" => t4gOQ L hsq (c₀.t4zMove L q₂)

/-- **The translation constant does not depend on the transition**: two constants `e`, `e'` with
`π(φ_{q₂}(q₂) + e) = π(φ_{q₁}(q₁)) = π(φ_{q₂}(q₂) + e')`, each the difference of small sections,
differ by less than `1`, hence agree. -/
theorem t4z_transl_unique {p₁ p₂ : O₁} {p₁' p₂' : O₂} {e e' : E}
    (He : torusPi L (nodeQ_c q₂ + e) = torusPi L (nodeQ_c q₁))
    (He' : torusPi L (nodeQ_c q₂ + e') = torusPi L (nodeQ_c q₁))
    (hη : saQEta p₁' = fun z => saQEta p₁ z + e)
    (hη' : saQEta p₂' = fun z => saQEta p₂ z + e') : e = e' := by
  have h := t4z_close (t4z_ball L (saQ_small p₁ (Sum.inl (pt 0))))
    (t4z_ball L (saQ_small p₂ (Sum.inl (pt 0)))) (t4z_ball L (saQ_small p₁' (Sum.inl (pt 0))))
    (t4z_ball L (saQ_small p₂' (Sum.inl (pt 0))))
  simp only [hη, hη', add_sub_cancel_left] at h
  have hc := torus_eq_of_close L (v := nodeQ_c q₂ + e) (w := nodeQ_c q₂ + e') (He.trans He'.symm)
    (by rwa [add_sub_add_left_eq_sub])
  exact add_left_cancel hc

/-- The reversed translation condition. -/
lemma t4z_He_neg {e : E} (He : torusPi L (nodeQ_c q₂ + e) = torusPi L (nodeQ_c q₁)) :
    torusPi L (nodeQ_c q₁ + -e) = torusPi L (nodeQ_c q₂) := by
  rw [map_add, ← He, map_add, map_neg, add_neg_cancel_right]

end Uniq

/-! ## 2. The transitions between nodal charts of one splitting -/

section Same

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L) (qs : Fin N → TorusQ L)

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "OM" => torusOmega L J₀ hsq hskew

variable {L hsq hskew As δs h0s hmonos c₀ qs}

/-- **An isomorphism between objects of the charts `(s, j)`, `(s, j')` is a translation.** -/
theorem t4z_trans_transl {s : Fin 3} {j j' : Fin N} {p : (PN s j).O} {p' : (PN s j').O}
    (f : StableMap.Iso ((PN s j).obj p).1 ((PN s j').obj p').1) :
    p'.down.1.1 = p.down.1.1 ∧ ∃ e : E, torusPi L (nodeQ_c (qs j') + e) =
      torusPi L (nodeQ_c (qs j)) ∧ saQEta p'.down = fun z => saQEta p.down z + e :=
  t4z_iso_transl L hskew (c₀ := c₀) (q₁ := qs j) (q₂ := qs j') f.unrelabel

/-- **The translation preserves the objects of the charts `(s, j)`, `(s, j')`.** -/
theorem t4z_tau_iso {s : Fin 3} {j j' : Fin N} {e : E}
    (He : torusPi L (nodeQ_c (qs j') + e) = torusPi L (nodeQ_c (qs j))) (x : (PN s j).O)
    (hx : x ∈ t4zDom L hsq c₀ (qs j) (qs j') e) :
    Nonempty (StableMap.Iso ((PN s j).obj x).1
      ((PN s j').obj (t4zTau L hsq c₀ (qs j) (qs j') e x)).1) := by
  have h : ((PN s j').obj (t4zTau L hsq c₀ (qs j) (qs j') e x)).1 = ((PN s j).obj x).1 :=
    congrArg (fun α => α.relabelMarked (t4gSigma s)) (t4zTau_obj L hskew He hx)
  rw [h]
  exact ⟨StableMap.Iso.refl _⟩

/-- The translation data of a transition. -/
theorem t4z_trans_data {s : Fin 3} {j j' : Fin N} (h : (PN s j).Trans (PN s j')) :
    ∃ e : E, torusPi L (nodeQ_c (qs j') + e) = torusPi L (nodeQ_c (qs j)) ∧
      h.src ∈ t4zDom L hsq c₀ (qs j) (qs j') e ∧
      h.tgt.down.1 = t4zFt L hsq c₀ (qs j) (qs j') e h.src.down.1 ∧
      saQEta h.tgt.down = fun z => saQEta h.src.down z + e := by
  obtain ⟨f⟩ := t4g_iso_of_trans h
  obtain ⟨ha, e, He, hη⟩ := t4z_trans_transl f
  have hb := t4z_blocks_of_eta L (c₀ := c₀) hη
  refine ⟨e, He, ?_, Prod.ext ha hb, hη⟩
  change ‖(t4zFt L hsq c₀ (qs j) (qs j') e h.src.down.1).2‖ < saQRad (E := E) (qs j')
  rw [← hb]
  exact h.tgt.down.2.2

/-- **The local transition property of `(Ψ_{s,j}, Ψ_{s,j'})` at every element**: the
translation `τ_e`. -/
theorem t4z_localTrans_same (s : Fin 3) (j j' : Fin N) :
    T4gLocalTrans _ _ (PN s j) (PN s j') := fun h => by
  obtain ⟨e, He, hmem, ht, -⟩ := t4z_trans_data h
  refine ⟨t4zDom L hsq c₀ (qs j) (qs j') e, t4zTau L hsq c₀ (qs j) (qs j') e,
    t4zTau L hsq c₀ (qs j') (qs j) (-e), isOpen_t4zDom _ _ _ _ _ e, hmem, ?_,
    fun x hx => t4z_tau_iso He x hx, ?_⟩
  · refine ULift.ext _ _ (Subtype.ext ?_)
    rw [t4zTau_of_mem hmem, ht]
  · have hd := t4zTau_isScDiffeoOn (L := L) (hsq := hsq) (c₀ := c₀) (q₁ := qs j) (q₂ := qs j') e
    rw [← t4zTau_image e] at hd
    exact hd

/-- **`T4gSameZero` for a common-atlas family.** -/
theorem t4z_sameZero (s : Fin 3) (j j' : Fin N) :
    T4gSameZero L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) s j j' :=
  fun h _ => t4z_localTrans_same s j j' h

end Same

/-! ## 3. Properness near the nodal points -/

section PropZ

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos c
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos c

/-- **Properness near the nodal points for the nodal charts of one splitting**: the part
`∀ j', (v1) for (Ψ_{s,j}, Ψ_{s,j'})` of `T4gNodeProperZero`. -/
def T4gNodeProperZeroSame (s : Fin 3) (j : Fin N) : Prop :=
  ∀ o : (PN s j).O, o.down.1.1 = 0 → ∃ U : Set (PN s j).O, IsOpen U ∧ o ∈ U ∧
    ∀ j', gwIsoPr_SeqV1 (PN s j) (PN s j') U

/-- **Properness near the nodal points for the smooth chart**: the part `(v1) for (Ψ_{s,j}, Ψ_sm)`
of `T4gNodeProperZero`.  Through the chart map `τ` of `T4gNodeChartE` it asks that a limit of
points `τ(p_k)`, `p_k` near `a = 0`, again lies in the image of `τ` (the inverse gluing is
uniformly continuous near `a = 0`). -/
def T4gNodeProperZeroSm (s : Fin 3) (j : Fin N) : Prop :=
  ∀ o : (PN s j).O, o.down.1.1 = 0 → ∃ U : Set (PN s j).O, IsOpen U ∧ o ∈ U ∧
    gwIsoPr_SeqV1 (PN s j) (PS) U

variable {L hsq hskew As δs h0s hmonos c}

/-- **`T4gNodeProperZero` is the conjunction of its two parts.** -/
theorem t4g_nodeProperZero_of {s : Fin 3} {j : Fin N}
    (Hm : T4gNodeProperZeroSm L hsq hskew As δs h0s hmonos c s j)
    (Hs : T4gNodeProperZeroSame L hsq hskew As δs h0s hmonos c s j) :
    T4gNodeProperZero L hsq hskew As δs h0s hmonos c s j := fun o ho => by
  obtain ⟨U₁, hU₁, ho₁, h₁⟩ := Hm o ho
  obtain ⟨U₂, hU₂, ho₂, h₂⟩ := Hs o ho
  exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨ho₁, ho₂⟩, h₁.mono inter_subset_left,
    fun j' => (h₂ j').mono inter_subset_right⟩

end PropZ

section PropFam

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c₀ : T4gNode L} {qs : Fin N → TorusQ L}

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)

/-- The neighbourhood `{‖v‖ < (‖v₀‖ + r)/2}` of `o = (a₀, v₀)`. -/
def t4zU {s : Fin 3} {j : Fin N} (o : (PN s j).O) : Set (PN s j).O :=
  {p | ‖p.down.1.2‖ < (‖o.down.1.2‖ + saQRad (E := E) (qs j)) / 2}

lemma isOpen_t4zU {s : Fin 3} {j : Fin N} (o : (PN s j).O) : IsOpen (t4zU o) :=
  isOpen_lt (continuous_norm.comp (continuous_snd.comp
    (continuous_subtype_val.comp continuous_uliftDown))) continuous_const

lemma mem_t4zU {s : Fin 3} {j : Fin N} (o : (PN s j).O) : o ∈ t4zU o := by
  have h : ‖o.down.1.2‖ < saQRad (E := E) (qs j) := o.down.2.2
  change ‖o.down.1.2‖ < (‖o.down.1.2‖ + saQRad (E := E) (qs j)) / 2
  linarith

/-- **(v1) for `(Ψ_{s,j}, Ψ_{s,j'})` on `t4zU o`**: all transitions are translations by one
constant `e`, so the sources are the translates by `-e` of the targets; these converge, and the
limit stays in the ball. -/
theorem t4z_seqV1_same {s : Fin 3} {j : Fin N} (o : (PN s j).O) (j' : Fin N) :
    gwIsoPr_SeqV1 (PN s j) (PN s j') (t4zU o) := by
  intro ek hU p' hp'
  choose e He hmem ht hη using fun k => t4z_trans_data (ek k)
  have he : ∀ k, e k = e 0 := fun k => t4z_transl_unique L (He k) (He 0) (hη k) (hη 0)
  have hsrc : ∀ k, (ek k).src.down.1 =
      t4zFt L hsq c₀ (qs j') (qs j) (-e 0) (ek k).tgt.down.1 := fun k => by
    rw [ht k, he k]
    exact (t4zFt_neg L hsq c₀ (qs j) (qs j') (e 0) _).symm
  have hlim : Tendsto (fun k => (ek k).src.down.1) atTop
      (𝓝 (t4zFt L hsq c₀ (qs j') (qs j) (-e 0) p'.down.1)) := by
    have h1 := ((continuous_t4zFt L hsq c₀ (qs j') (qs j) (-e 0)).tendsto _).comp
      (((continuous_subtype_val.comp continuous_uliftDown).tendsto p').comp hp')
    exact h1.congr fun k => (hsrc k).symm
  have hn : ‖(t4zFt L hsq c₀ (qs j') (qs j) (-e 0) p'.down.1).2‖ ≤
      (‖o.down.1.2‖ + saQRad (E := E) (qs j)) / 2 :=
    le_of_tendsto' (((continuous_norm.comp continuous_snd).tendsto _).comp hlim)
      fun k => (hU k).le
  have hR : ‖o.down.1.2‖ < saQRad (E := E) (qs j) := o.down.2.2
  have hD : p' ∈ t4zDom L hsq c₀ (qs j') (qs j) (-e 0) := by
    change ‖(t4zFt L hsq c₀ (qs j') (qs j) (-e 0) p'.down.1).2‖ < saQRad (E := E) (qs j)
    linarith
  obtain ⟨f⟩ := t4z_tau_iso (s := s) (t4z_He_neg L (He 0)) p' hD
  refine ⟨id, strictMono_id, t4gTr _ p' f.symm, ?_⟩
  change Tendsto (fun k => (ek k).src) atTop
    (𝓝 (t4zTau L hsq c₀ (qs j') (qs j) (-e 0) p'))
  have h2 : (t4zTau L hsq c₀ (qs j') (qs j) (-e 0) p').down.1 =
      t4zFt L hsq c₀ (qs j') (qs j) (-e 0) p'.down.1 := t4zTau_of_mem hD
  have h3 : Tendsto (fun k => (ek k).src.down) atTop
      (𝓝 (t4zTau L hsq c₀ (qs j') (qs j) (-e 0) p').down) := by
    refine tendsto_subtype_rng.2 ?_
    rw [h2]
    exact hlim
  exact (continuous_uliftUp.tendsto _).comp h3

variable (L hsq hskew As δs h0s hmonos c₀ qs) in
/-- **`T4gNodeProperZeroSame` for a common-atlas family.** -/
theorem t4z_properZeroSame (s : Fin 3) (j : Fin N) :
    T4gNodeProperZeroSame L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) s j :=
  fun o _ => ⟨t4zU o, isOpen_t4zU o, mem_t4zU o, t4z_seqV1_same o⟩

end PropFam

/-! ## 4. The global assembly for a common-atlas family -/

section Asm

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c₀ : T4gNode L} {qs : Fin N → TorusQ L}

local notation "CC" => t4zFam L c₀ qs

/-- **The local transition property of every pair of distinct charts of a common-atlas family**,
from the chart maps of the nodal charts into the smooth chart alone. -/
theorem t4z_hL_of_charts (H : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos CC s j) :
    ∀ i i', i ≠ i' → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos CC i)
      (t4gZPsi L hsq hskew As δs h0s hmonos CC i') :=
  t4g_hL_of_charts H fun s j j' _ => t4z_sameZero s j j'

/-- **Memoir Theorem 3.22 for a common-atlas family**, for every transition data, from the chart
maps with their ends and properness near the nodal points for the smooth chart. -/
theorem t4z_theorem_3_22_of_charts
    (H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos CC s j)
    (P : ∀ s j, T4gNodeProperZeroSm L hsq hskew As δs h0s hmonos CC s j)
    (T : (t4gZUC L hsq hskew As δs h0s hmonos CC).TransitionData) :
    Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos CC) T :=
  t4g_theorem_3_22_of_charts H
    (fun s j => t4g_nodeProperZero_of (P s j)
      (t4z_properZeroSame L hsq hskew As δs h0s hmonos c₀ qs s j)) T

/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0` for a common-atlas family**
(memoir Theorem 1.6 through `memoir_polyfold_structure`), from the chart map of `12 | 34`
(`T4gNodeSmSc`), the relabellings of the smooth chart (`T4gSmRel`, `s = 1, 2`), and properness
near the nodal points for the smooth chart (`T4gNodeProperZeroSm`); the transitions between
nodal charts of one splitting and properness among them are proved (`t4z_sameZero`,
`t4z_properZeroSame`). -/
theorem memoir_polyfold_structure_torus4_glob_fam
    (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos CC j)
    (HR : ∀ s, s ≠ 0 → T4gSmRel L As δs h0s hmonos s)
    (P : ∀ s j, T4gNodeProperZeroSm L hsq hskew As δs h0s hmonos CC s j) :
    ∃ H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos CC s j,
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos CC).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
          (t4z_hL_of_charts (fun s j => (H s j).chart))) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
        (t4z_hL_of_charts (fun s j => (H s j).chart))) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
          (t4z_hL_of_charts (fun s j => (H s j).chart)))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC)
            hm).toGroupoidStr.OrbitSpace) := by
  have H := t4g_nodeChartE_all_rel (hskew := hskew) H0 HR
  exact ⟨H, memoir_polyfold_structure_torus4_glob_proper H (fun s j j' _ => t4z_sameZero s j j')
    fun s j => t4g_nodeProperZero_of (P s j)
      (t4z_properZeroSame L hsq hskew As δs h0s hmonos c₀ qs s j)⟩

/-- **The same, from the local form `T4gNodeSmScLoc` of the chart map of `12 | 34`.** -/
theorem memoir_polyfold_structure_torus4_glob_fam_loc
    (H0 : ∀ j, T4gNodeSmScLoc L hsq As δs h0s hmonos CC j)
    (HR : ∀ s, s ≠ 0 → T4gSmRel L As δs h0s hmonos s)
    (P : ∀ s j, T4gNodeProperZeroSm L hsq hskew As δs h0s hmonos CC s j) :
    ∃ H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos CC s j,
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos CC).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
          (t4z_hL_of_charts (fun s j => (H s j).chart))) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
        (t4z_hL_of_charts (fun s j => (H s j).chart))) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
          (t4z_hL_of_charts (fun s j => (H s j).chart)))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC)
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure_torus4_glob_fam (fun j => t4g_nodeSmSc_of_loc hskew (H0 j)) HR P

end Asm

end GWMemoir
