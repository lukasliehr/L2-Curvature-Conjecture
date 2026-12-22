import Curvature.Optical.Negative.Bianchi.Bounds.Screen
import Curvature.Geometry.Bochner.Norm

/-!
# Components in the spatial basis V, e₁, e₂

For `st:mainresultpres:retained-null:bianchi` split the actual
Riemannian squared lengths of the second form and acceleration
into their normal and screen terms. Both orders of the mixed slots
of k occur, so the tangential row κ contributes twice.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation
open Bel.Null (Index)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {o : f.Oriented} {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

namespace Negative

def kNorm (f : Negative a O) (p : I × M) :=
  f.spatialNorm p (Tensor.ofFormField (a.second p.1) p.2)

def aNorm (_f : Negative a O) (p : I × M) :=
  Real.sqrt (a.h p.1 p.2 (Phase.logGradient a p) (Phase.logGradient a p))

theorem kNorm_nonneg (f : Negative a O) (p : I × M) : 0 ≤ f.kNorm p := Real.sqrt_nonneg _
theorem aNorm_nonneg (f : Negative a O) (p : I × M) : 0 ≤ f.aNorm p := Real.sqrt_nonneg _

end Negative

namespace Bianchi.Frame

variable (F : Frame f o p)

def spatial : Fin 3 → TangentSpace S p.2 :=
  Fin.cons (f.V p : ℝ × E).2 (fun i : Index => (F.e i p : ℝ × E).2)

theorem spatial_zero : F.spatial 0 = (f.V p : ℝ × E).2 := rfl
theorem spatial_succ (i : Index) : F.spatial i.succ = (F.e i p : ℝ × E).2 := Fin.cons_succ _ _ _

theorem spatial_cross (i : Index) : a.h p.1 p.2 (F.spatial 0) (F.spatial i.succ) = 0 := by
  have he : a.metric p (f.V p) (F.e i p) = 0 := ((F.frame.vector i).2 p F.mem).2
  rw [a.metric_apply,f.phase.horizontal_N,mul_zero,zero_mul,zero_add] at he
  rw [F.spatial_zero,F.spatial_succ]
  exact he

theorem spatial_gram (i j : Fin 3) :
    a.h p.1 p.2 (F.spatial i) (F.spatial j) = if i = j then 1 else 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact f.V_unit F.hp
  · rw [F.spatial_cross,if_neg (Ne.symm (Fin.succ_ne_zero _))]
  · rw [(a.riemannian p.1 p.1.property).symm p.2,F.spatial_cross,if_neg (Fin.succ_ne_zero _)]
  · rename_i i j
    have hh := (f.gamma_eq (F.basis F.mem i) (F.basis F.mem j)).symm.trans (F.ortho F.mem i j)
    rw [F.basis_val,F.basis_val] at hh
    simpa only [F.spatial_succ,Fin.succ_inj] using! hh

theorem spatial_basis :
    ∃ b : Basis (Fin 3) ℝ (TangentSpace S p.2), ⇑b = F.spatial ∧
      Observer.OrthoFrame (a.h p.1 p.2).toBilinForm b := by
  letI := tangent_finite S p.2
  have hi : LinearIndependent ℝ F.spatial := by
    refine Fintype.linearIndependent_iff.mpr fun r hr i => ?_
    have he := congrArg (a.h p.1 p.2 (F.spatial i)) hr
    simpa only [map_sum,map_smul,F.spatial_gram,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Fintype.sum_ite_eq,map_zero] using he
  have hc : Fintype.card (Fin 3) = finrank ℝ (TangentSpace S p.2) := by
    rw [Fintype.card_fin,tangent_finrank,f.dimension]
  let b := basisOfLinearIndependentOfCardEqFinrank hi hc
  have hb : ⇑b = F.spatial := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  exact ⟨b,hb,fun i j => by rw [hb]; exact F.spatial_gram i j⟩

theorem kNorm_sq_spatial :
    f.kNorm p ^ 2 = ∑ i, ∑ j, (a.second p.1 p.2 (F.spatial i) (F.spatial j))^2 := by
  letI := tangent_finite S p.2
  obtain ⟨b,hb,ho⟩ := F.spatial_basis
  have he (i j) : (a.riemannian p.1 p.1.property).flat p.2 (b i) (b j) =
      if i = j then 1 else 0 := ho i j
  rw [Negative.kNorm,Negative.spatialNorm,Bochner.tensorNorm_sq,Tensor.metricPair_ortho he,
    Bochner.sum_rank_two]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Tensor.components_eq_evaluate,Tensor.ofFormField,Tensor.ofBilinear_apply,sq,← hb]
  rfl

theorem kappa_entry (i : Index) :
    a.second p.1 p.2 (F.spatial 0) (F.spatial i.succ) = F.comp f.kappa i := by
  rw [F.spatial_zero,F.spatial_succ]
  have h := f.kappa_apply (F.basis F.mem i)
  rw [F.basis_val] at h
  exact h.symm

theorem kP_entry (i j : Index) :
    a.second p.1 p.2 (F.spatial i.succ) (F.spatial j.succ) = F.matrix f.kP i j := by
  letI := tangent_finite A p
  rw [F.spatial_succ,F.spatial_succ]
  have h := f.kP_apply (F.basis F.mem i) (F.basis F.mem j)
  rw [F.basis_val,F.basis_val] at h
  exact h.symm

include F in
theorem kNorm_sq :
    f.kNorm p ^ 2 = f.delta p ^ 2 + 2 * f.screenNorm f.kappa p ^ 2 + f.screenNorm f.kP p ^ 2 := by
  have hk (i : Index) : a.second p.1 p.2 (F.spatial i.succ) (F.spatial 0) = F.comp f.kappa i :=
    (Phase.spatial_second_symm a _ _ _ _).trans (F.kappa_entry i)
  have he : a.second p.1 p.2 (F.spatial 0) (F.spatial 0) = f.delta p := rfl
  rw [F.kNorm_sq_spatial,F.one_sq,F.two_sq]
  simp only [Fin.sum_univ_succ (n := 2),he,hk,F.kappa_entry,F.kP_entry,Finset.sum_add_distrib]
  ring

include F in
theorem aNorm_sq :
    f.aNorm p ^ 2 = f.q p ^ 2 + f.screenNorm f.v p ^ 2 := by
  obtain ⟨b,hb,ho⟩ := F.spatial_basis
  let v := Phase.logGradient a p
  have he (i : Fin 3) : b.repr v i = a.h p.1 p.2 v (F.spatial i) := by
    rw [← ho.coord,hb]
    rfl
  have hs : a.h p.1 p.2 v v = ∑ i, (a.h p.1 p.2 v (F.spatial i))^2 := by
    simpa only [he] using! ho.squared v
  have hn : 0 ≤ a.h p.1 p.2 v v := hs.symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx (i : Index) : a.h p.1 p.2 v (F.spatial i.succ) = F.comp f.v i := by
    rw [F.spatial_succ]
    have h := f.v_apply (F.basis F.mem i)
    rw [F.basis_val] at h
    exact h.symm
  rw [Negative.aNorm,Real.sq_sqrt hn,hs,Fin.sum_univ_succ,F.one_sq,f.q_eq F.hp,F.spatial_zero]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [hx])

end Bianchi.Frame
end Curvature.Optical
