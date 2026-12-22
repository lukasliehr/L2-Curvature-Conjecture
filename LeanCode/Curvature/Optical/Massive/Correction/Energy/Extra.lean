import Curvature.Optical.Massive.FaceTraces.Reading
import Curvature.Optical.Massive.Data.Slot

/-!
# The differentiated block in the full ambient sum

The extra index is the first slot of the gradient and the final
letter of the mixed tensor word. Reading a column in that slot
restores the original inclusion and its parallel projection.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces.Encoding

open Sharp (X)
open Sharp.Frame (Leaf Word)
open Slot (col col_ext more)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ι : Type*} [Fintype ι] {p q : ι → ℕ} (J : Encoding W p q)

def insert (v : G W) : Ambient p (more q) :=
  WithLp.toLp 2 fun b => WithLp.toLp 2 fun w =>
    J.incl (v (w (Fin.last (p b + q b)))) b (Fin.init w)

theorem col_insert (v : G W) (i : Fin 2) :
    col p q i (J.insert v) = J.incl (v i) := by
  apply PiLp.ext
  intro b
  apply PiLp.ext
  intro w
  rw [Slot.col_apply]
  change J.incl (v ((Fin.snoc w i : Word (p b+q b+1)) (Fin.last (p b+q b))))
    b (Fin.init (Fin.snoc w i : Word (p b+q b+1))) = _
  rw [Fin.snoc_last,Fin.init_snoc]

theorem insert_norm (v : G W) : ‖J.insert v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,Slot.col_inner,Sobolev.gradient_norm_sq]
  simp only [J.col_insert,real_inner_self_eq_norm_sq,J.incl.norm_map]

def extraIncl : G W →ₗᵢ[ℝ] Ambient p (more q) where
  toFun := J.insert
  map_add' u v := col_ext p q fun i => by
    rw [J.col_insert,PiLp.add_apply,map_add,map_add,J.col_insert,J.col_insert]
  map_smul' c v := col_ext p q fun i => by
    rw [J.col_insert,PiLp.smul_apply,map_smul,map_smul,J.col_insert,RingHom.id_apply]
  norm_map' := J.insert_norm

def extra : Encoding (G W) p (more q) where
  incl := J.extraIncl
  proj L := (J.proj L).adjoin
  constant L L' x y := by
    apply ContinuousLinearMap.ext
    intro v
    apply col_ext p q
    intro i
    change col p q i ((J.proj L).adjoinMap x v) =
      col p q i ((J.proj L').adjoinMap y v)
    rw [Projection.adjoin_col,Projection.adjoin_col,J.constant L L' x y]
  range L x v := by
    change (J.proj L).adjoinMap x v = v ↔ v ∈ Set.range J.insert
    constructor
    · intro he
      have hh (i : Fin 2) : ∃ w, J.incl w = col p q i v := by
        apply (J.range L x _).mp
        rw [← Projection.adjoin_col,he]
      choose w hw using hh
      refine ⟨WithLp.toLp 2 w,col_ext p q fun i => ?_⟩
      rw [J.col_insert]
      exact hw i
    rintro ⟨w,rfl⟩
    refine col_ext p q fun i => ?_
    rw [Projection.adjoin_col,J.col_insert]
    exact (J.range L x _).mpr ⟨_,rfl⟩

theorem extra_apply (v : G W) (i : Fin 2) :
    col p q i (J.extra.incl v) = J.incl (v i) := J.col_insert v i

end Curvature.Optical.Massive.FaceTraces.Encoding
