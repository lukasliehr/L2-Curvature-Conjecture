import Curvature.Initial.ForcedStrip.VectorTrace.Basic
import Curvature.Initial.ForcedStrip.Levels.Joint

/-!
# Regularity of the trace and the normal slot

In `st:initial-angular:vector-trace-prop` the trace of T is taken
with the ambient metric. Write it in fixed coordinates on the open
neighbourhood of each point, without differentiating a moving frame.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form coord)
open Sobolev (axis)
open Phase (coordinate)

def oneArray : (Ambient →L[ℝ] ℝ) →L[ℝ] AmbientTensor 0 1 :=
  LinearMap.toContinuousLinearMap {
    toFun l := WithLp.toLp 2 fun I => l (axis (I.2 0))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2}

theorem regular_component (hV : Regular (F.S w) V) (i : Fin 3) :
    Regular (F.S w) (coordinate V i) :=
  hV.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem regular_remainder (hV : Regular (F.S w) V) (c : Ambient) :
    Regular (F.S w) (V - fun _ => c) :=
  hV.post (φ := fun z => z - c) (contDiff_id.sub contDiff_const)

theorem regular_prod {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set Ambient} {u : Ambient → E} {v : Ambient → G}
    (hu : Regular S u) (hv : Regular S v) : Regular S (fun x => (u x,v x)) := by
  intro x hx
  obtain ⟨O,a,ho,hm,ha,he⟩ := hu x hx
  obtain ⟨P,b,hp,hn,hb,hf⟩ := hv x hx
  refine ⟨O ∩ P,fun y => (a y,b y),ho.inter hp,⟨hm,hn⟩,
    (ha.mono inter_subset_left).prodMk (hb.mono inter_subset_right),?_⟩
  intro y hy
  exact Prod.ext (he ⟨hy.1.1,hy.2⟩) (hf ⟨hy.1.2,hy.2⟩)

theorem regular_dP (H : Datum τ CL ε g k F) {φ : Ambient → ℝ} (hφ : Regular (F.S w) φ) :
    Regular (F.S w) (F.dP g w φ) := by
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hh := ((H.ambient.joint_inverse F).restrict w).apply (hφ.differential (F.unique w))
  have hr := (((H.ambient.joint_form F).restrict w).apply hh).apply hn
  exact (regular_prod hh (regular_prod hr hn)).post
    (φ := fun z => z.1 - z.2.1 • z.2.2) (by fun_prop)

theorem regular_normalForm (H : Datum τ CL ε g k F) (hT : Regular (F.S w) T) :
    Regular (F.S w) (normalForm F g w T) :=
  ((hT.post covTwoL.contDiff).apply ((H.inverse.joint_N H.ambient).restrict w)).post
    oneArray.contDiff

theorem trace_eq (H : Datum τ CL ε g k F) (T : Ambient → AmbientTensor 0 2) (x : Ambient) :
    trace g T x = ∑ i, ∑ j, (g x)⁻¹ i j * T x (Fin.elim0,![i,j]) := by
  rw [trace,frame_form (H.ambient.data.positive x) (covTwo (T x))]
  simp only [covTwo_axis]

theorem regular_trace (H : Datum τ CL ε g k F) (hT : Regular (F.S w) T) :
    Regular (F.S w) (trace g T) := by
  intro x hx
  obtain ⟨O,A,ho,hm,hA,he⟩ := hT x hx
  refine ⟨O,trace g A,ho,hm,?_,?_⟩
  · rw [funext (trace_eq H A)]
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    have hi := (coord i j).contDiff.comp
      (Parabolic.Graph.inverse_smooth H.ambient.data.metric H.ambient.data.positive)
    exact hi.contDiffOn.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) ((Fin.elim0,![i,j]) : Slot 0 2)).contDiff.comp_contDiffOn hA)
  · intro y hy
    simp only [trace,he hy]

end Curvature.Initial.ForcedStrip.VectorTrace
