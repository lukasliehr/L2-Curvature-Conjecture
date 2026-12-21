import Curvature.Registration.StripData.Window
import Curvature.Registration.MatchedData

/-!
# The two physical caps of a registered strip

For `st:fd188-1:strip-data` and `st:fd188-1:strip`, the full leaf
identifications preserve the scaled metric and scaled second form.
The physical comparison label space is the terminal fibre.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.StripWindow
open Harmonic (X)
open Temporal (Leaf inclusion)
open MaximalSlab (transferCharts transferManifold transferDiffeo)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {K v₀ : ℝ} (W : StripWindow K v₀)

abbrev γ (s : W.times) := inducedField S A (inclusion W.times W.clock s) W.metric
abbrev k (s : W.times) := (W.slab.level s).second
abbrev g₀ (s : W.J) := inducedField S W.I (inclusion W.J.toDomain W.t s) W.g
abbrev k₀ (s : W.J) := (W.dev.space.spacelike s).k

private theorem cast_forms {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold A ∞ M] {L L' : M → Prop} (e : L = L') [ChartedSpace X (Subtype L')]
    [IsManifold S ∞ (Subtype L')] {g : BilinearField A M} {t : M → ℝ}
    {hg : IsLorentzian A g} (H : MaximalSlab.Level hg t L') :
    letI := transferCharts e
    letI := transferManifold e
    ∀ B : MaximalSlab.Level hg t L,
      inducedField S S (transferDiffeo e) (inducedField S A (Subtype.val : Subtype L' → M) g) =
        inducedField S A (Subtype.val : Subtype L → M) g ∧
      inducedField S S (transferDiffeo e) H.second = B.second := by
  subst L
  intro B
  constructor <;> funext p <;> ext u v <;>
    change inducedField S S id _ p u v = _ <;> rw [inducedField_apply,mfderiv_id] <;> rfl

theorem original_forms (s : W.times) :
    inducedField S S (W.original s) ((W.r^2)⁻¹ • W.g₀ (W.oldTime s)) = W.γ s ∧
    inducedField S S (W.original s) (W.r⁻¹ • W.k₀ (W.oldTime s)) = W.k s := by
  let i := (W.unscaled.index W.b.val W.scale).symm s
  let f := W.unscaled.relabel W.b.val W.scale s
  let e := TimeCut.leafDiffeomorph (t := W.t) (K := W.domain)
    (J := W.J.toDomain) W.within_domain i
  have h := cast_forms (W.unscaled.predicate W.b.val W.scale s)
    (W.unscaled.level_scale W.b.val W.scale i) (W.slab.level s)
  have he : ⇑(W.original s) = e ∘ f := rfl
  rw [he]
  constructor
  · have H : inducedField S S e ((W.r^2)⁻¹ • W.g₀ (W.oldTime s)) =
        inducedField S A (inclusion W.domain W.originalClock i) W.metric := by
      have hi := W.chart.leaf_isometry W.dev.space W.within_domain i
      exact congrArg ((W.r^2)⁻¹ • ·) hi.symm
    exact (IsometricPullback.induced_comp f.contMDiff e.contMDiff _).symm.trans
      ((congrArg (inducedField S S f) H).trans h.1)
  · have H : inducedField S S e (W.r⁻¹ • W.k₀ (W.oldTime s)) =
        (W.unscaled.level_scale W.b.val W.scale i).second := by
      have hk := W.chart.leaf_second W.dev.space W.dev.product W.within_domain i
      exact (congrArg (W.r⁻¹ • ·) hk).trans (W.unscaled.scale_second W.b.val W.scale i).symm
    exact (IsometricPullback.induced_comp f.contMDiff e.contMDiff _).symm.trans
      ((congrArg (inducedField S S f) H).trans h.2)

def full (s : W.times) (u : W.J) (h : W.oldTime s = u) :
    W.Slice s ≃ₘ^∞⟮S,S⟯ W.Original u := h ▸ W.original s

theorem full_apply (s : W.times) {u : W.J} (h : W.oldTime s = u) (x : W.Slice s) :
    (W.full s u h x).val = x.val.val := by
  subst u
  exact W.original_apply s x

theorem full_forms (s : W.times) {u : W.J} (h : W.oldTime s = u) :
    inducedField S S (W.full s u h) ((W.r^2)⁻¹ • W.g₀ u) = W.γ s ∧
    inducedField S S (W.full s u h) (W.r⁻¹ • W.k₀ u) = W.k s := by
  subst u
  exact W.original_forms s

abbrev lower := W.full W.past W.a W.oldTime_past
abbrev upper := W.full W.cap W.b W.oldTime_cap

theorem terminal_forms :
    inducedField S S W.upper ((W.r^2)⁻¹ • W.g₀ W.b) = W.γ W.cap ∧
    inducedField S S W.upper (W.r⁻¹ • W.k₀ W.b) = W.k W.cap :=
  W.full_forms _ W.oldTime_cap

instance slice_countable (s : W.times) : SecondCountableTopology (W.Slice s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
instance slice_connected (s : W.times) : ConnectedSpace (W.Slice s) :=
  let e := (W.dev.slice (W.oldTime s)).trans (W.original s).symm
  e.surjective.connectedSpace e.continuous

variable (p : FamilyParameters) {η : ℝ} (hη : 0 < η)

theorem physical :
    Physical A W.metric W.times W.clock (W.slab.product W.cap)
      (p.terminal W.d_pos hη).lower (p.terminal W.d_pos hη).upper (W.γ W.cap) := by
  refine ⟨?_,W.slab.space,W.slab.cauchy_time,W.slab.parametrization W.cap,
    (W.slab.level W.cap).spatial,(W.slab.level W.cap).complete⟩
  rw [(p.terminal W.d_pos hη).lower_terminal rfl,(p.terminal W.d_pos hη).upper_terminal rfl]
  exact W.slab.interval

theorem physical_flow (s u : W.times) (x : W.Slice s) :
    (W.physical p hη).leafFlow s u x = W.slab.flow s u x := by
  have he (v : W.times) : (W.physical p hη).slice v = W.slab.flow W.cap v := by
    ext y
    rfl
  rw [Physical.leafFlow,he,he]
  exact (W.slab.flow_formula W.cap s u x).symm

theorem terminal_flow (x : W.Slice W.past) :
    W.upper ((W.physical p hη).leafFlow W.past W.cap x) =
      W.transport W.a W.b (W.lower x) := by
  apply Subtype.ext
  rw [W.physical_flow,W.transport_apply]
  unfold upper lower
  rw [W.full_apply,W.full_apply,W.flow_apply,W.oldTime_cap]

structure ShiftedBounds (η : ℝ) : Prop where
  lapse : ∀ x, lapse A W.metric W.clock x ≤ 1
  second : ∀ s : W.times, W.slab.kL4 s ≤ ENNReal.ofReal (η/2)
  log : ∀ s : W.times, ∀ x : W.Slice s, (W.slab.level s).logLength x ≤ η/2

theorem physical_bound (H : W.ShiftedBounds η) :
    (W.physical p hη).kL4Sup + (W.physical p hη).logSup ≤ ENNReal.ofReal η := by
  have hk : (W.physical p hη).kL4Sup ≤ ENNReal.ofReal (η/2) := iSup_le H.second
  have hl : (W.physical p hη).logSup ≤ ENNReal.ofReal (η/2) :=
    iSup_le fun s => iSup_le fun x => ENNReal.ofReal_le_ofReal (H.log s x)
  refine (add_le_add hk hl).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end Curvature.Registration.StripWindow
