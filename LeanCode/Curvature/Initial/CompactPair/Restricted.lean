import Curvature.Initial.CompactPair.Absolute

/-!
# Borel coefficients on the two caps

No measurability off the caps is required. Values there do not
affect the integral. The finite sum identity works for a list,
including repeated coefficients and the empty list.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CompactPair
open Angular (Sphere Space)
open Parabolic.Graph (Ambient Field)
open DiagonalCaps (Geometry Caps Side pairing)
open Inversion (Seed Amplitude flat)
open Differentiate (unit normalization)
open StructuredSymbol (Pair Symbol S1)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

theorem measurable_iff (M : Coefficient) :
    Measurable (onRegion P M) ↔
      Measurable ((region P).restrict (fun z : Domain => M z.1 z.2.1 z.2.2)) := by
  have he : (region P).restrict (onRegion P M) =
      (region P).restrict (fun z : Domain => M z.1 z.2.1 z.2.2) :=
    funext fun x => indicator_of_mem x.property (fun z => M z.1 z.2.1 z.2.2)
  constructor
  · intro hm
    rw [← he]
    exact hm.comp measurable_subtype_coe
  intro hm
  apply measurable_of_restrict_of_restrict_compl (measurable_region P)
  · rwa [he]
  have hz : ((region P)ᶜ).restrict (onRegion P M) = fun _ => 0 :=
    funext fun x => indicator_of_notMem x.property (fun z => M z.1 z.2.1 z.2.2)
  rw [hz]
  exact measurable_const

variable (f : P.pair.left.inputs) (g : P.pair.right.inputs)

theorem I_congr {M N : Coefficient}
    (h : ∀ w ∈ P.pair.left.cap, ∀ z ∈ P.pair.right.cap, ∀ x, M x w z = N x w z) :
    I P f g M = I P f g N := by
  apply congrArg ((normalization : ℂ)^2 * ·)
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_spectral P)] with y hy
  rw [kernel,kernel,h _ hy.1.2 _ hy.2.2]

theorem I_list {ι : Type*} (l : List ι) (V : ι → Coefficient)
    (hi : ∀ i ∈ l, Integrable (kernel P f g (V i)) ((frequencies P).prod P.G.volumeG)) :
    I P f g (fun x w z => (l.map fun i => V i x w z).sum) =
      (l.map fun i => I P f g (V i)).sum := by
  suffices hh : Integrable (kernel P f g (fun x w z => (l.map fun i => V i x w z).sum))
      ((frequencies P).prod P.G.volumeG) ∧
      I P f g (fun x w z => (l.map fun i => V i x w z).sum) =
        (l.map fun i => I P f g (V i)).sum from hh.2
  induction l with
  | nil =>
    have he : kernel P f g (fun _ _ _ => 0) = fun _ => 0 := by
      funext y
      simp [kernel]
    simp [I,he]
  | cons i l ih =>
    obtain ⟨hl,he⟩ := ih (fun j hj => hi j (List.mem_cons_of_mem _ hj))
    let W := fun x w z => (l.map fun j => V j x w z).sum
    have hk : kernel P f g (fun x w z => ((i :: l).map fun j => V j x w z).sum) =
        kernel P f g (V i) + kernel P f g W := by
      funext y
      simp only [kernel,W,List.map_cons,List.sum_cons,mul_add,Pi.add_apply]
    have hj := hi i List.mem_cons_self
    refine ⟨hk.symm ▸ hj.add hl,?_⟩
    rw [List.map_cons,List.sum_cons,← he,I,hk]
    simp only [Pi.add_apply]
    change Integrable (kernel P f g W) _ at hl
    rw [integral_add hj hl,mul_add]
    rfl

end Curvature.Initial.CompactPair
