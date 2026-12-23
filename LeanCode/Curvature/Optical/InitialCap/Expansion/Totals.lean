import Curvature.Optical.InitialCap.Expansion.Mass
import Curvature.Optical.InitialCap.Expansion.Second
import Curvature.Optical.InitialCap.Expansion.Sums

/-!
# The sums on a uniform family of sections

For Lemma `st:fd096-3:expansion`. Each of the sums of norms on the sections of a uniform family is
bounded by one constant times the size.
-/

open Filter MeasureTheory Metric Set Matrix Module
open scoped ENNReal Real ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (field)
open Sharp (X Cutoff)
open Heat (Profiles)
open Bootstrap

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Extended sizes bounded by a constant times the size. -/
def Linear {ι : Type*} (η : ι → ℝ) (φ : ι → ℝ≥0∞) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ i, φ i ≤ ENNReal.ofReal (A * η i)

theorem Linear.add {ι : Type*} {η : ι → ℝ} {φ ψ : ι → ℝ≥0∞} (h : Linear η φ) (k : Linear η ψ)
    (hη : ∀ i, 0 ≤ η i) : Linear η fun i => φ i + ψ i := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨A+B,add_nonneg hA hB,fun i => (add_le_add (ha i) (hb i)).trans_eq ?_⟩
  rw [← ENNReal.ofReal_add (mul_nonneg hA (hη i)) (mul_nonneg hB (hη i)),add_mul]

namespace Family
variable {ι : Type*} {F : Family ι} {q : ℕ} {G : ∀ _ : ι, Bootstrap.Field q}

theorem HalfTensor.linear (h : F.HalfTensor G) (p : Profiles) :
    Linear F.η (fun i => fieldNorm (F.P i) (G i)) ∧
    Linear F.η (fun i => Planar.fractional (Root.leaf (F.P i)) (1/2) (G i)) ∧
    Linear F.η (fun i => Planar.fractional (Root.leaf (F.P i)) (1/8) (G i)) ∧
    Linear F.η (fun i => areaNorm (F.P i) 2 (G i)) ∧
    Linear F.η (fun i => areaNorm (F.P i) 4 (G i)) ∧
    Linear F.η (fun i => heatBlocks p (Root.leaf (F.P i)) (G i)) := by
  obtain ⟨A,hA,h⟩ := h.bounds Heat.Bands.Cutoff.standard p
  have h₁ : Linear F.η (fun i => Planar.fractional (Root.leaf (F.P i)) (1/2) (G i)) :=
    ⟨A,hA,fun i => (h i).half⟩
  have h₂ : Linear F.η (fun i => areaNorm (F.P i) 2 (G i)) := ⟨A,hA,fun i => (h i).two⟩
  have h₃ : Linear F.η (fun i => areaNorm (F.P i) 4 (G i)) := ⟨A,hA,fun i => (h i).four⟩
  exact ⟨h₁.add (h₂.add h₃ F.nonneg) F.nonneg,h₁,⟨A,hA,fun i => (h i).eighth⟩,h₂,h₃,
    ⟨A,hA,fun i => (h i).heat⟩⟩

variable (F)

theorem graph_linear : Linear F.η fun i => (F.S i).graphNorm (F.C i).arrays (F.P i) := by
  obtain ⟨A,hA,h⟩ := F.coordinate_bound
  exact ⟨A,hA,fun i => ((F.S i).graph_coordinate (R := (F.C i).arrays)
    (F.P_matrix i)).trans_le (h i)⟩

theorem list_linear : Linear F.η fun i => (F.S i).listNorm (F.C i).arrays (F.P i) := by
  have hη := F.nonneg
  let p : Profiles := (Profiles.exists_order 2 le_rfl).choose
  have h₁ := (F.tensor_chi.linear p).1
  have h₂ := (F.tensor_kP.linear p).1
  have h₃ := (F.tensor_kappa.linear p).1
  have h₄ := (F.tensor_zeta.linear p).1
  have h₅ := (F.tensor_d.linear p).1
  have h₆ := (F.tensor_nu.linear p).1
  have h₇ := (F.tensor_dlogb.linear p).1
  have h₈ := (F.tensor_kappaBar.linear p).1
  dsimp only [Section.listNorm,Slice.arrays]
  exact ((((((h₁.add h₂ hη).add h₃ hη).add h₄ hη).add h₅ hη).add h₆ hη).add h₇ hη).add h₈ hη

theorem entries_linear : Linear F.η fun i =>
    CutTrace.listSize (1/2) ((F.S i).entries (F.C i).arrays) := by
  obtain ⟨A,hA,h⟩ := Half.listed
    (t := fun (a : Fin 3 × Fin 3) i => (F.S i).entries (F.C i).arrays a)
    fun a => (F.half_adapted a.1 a.2).congr fun _ _ => rfl
  exact ⟨A,hA,h⟩

theorem scalar_linear {f : ι → X → ℝ} (h : Half F.η f) :
    Linear F.η fun i => CutTrace.size (1/2) (f i) := by
  obtain ⟨A,hA,h⟩ := h.bound (ContinuousLinearMap.id ℝ ℝ)
  exact ⟨A,hA,fun i => (h i).size_le⟩

variable {F}

theorem tau_linear (A : F.Normal) : Linear F.η fun i =>
    ⨆ y, ENNReal.ofReal |(F.C i).tau (F.w i) ((F.S i).X y)| :=
  ⟨A.B,A.nonneg,fun i => iSup_le fun _ => ENNReal.ofReal_le_ofReal (A.near i _)⟩

theorem mass_linear (A : F.Normal) (p : Profiles) :
    Linear F.η fun i => (F.S i).massNorm (F.C i).arrays (F.P i) p := by
  have hη := F.nonneg
  have h₁ := F.entries_linear
  have h₂ : Linear F.η fun i => CutTrace.size (1/2) (fun y =>
    (F.C i).n ((F.S i).X y) * (F.C i).d (F.w i) ((F.S i).X y)) := F.scalar_linear F.half_nd
  have h₃ := tau_linear A
  have h₄ := ((tensor_Ntau A).linear p).2.2.1
  have h₅ := ((tensor_dPtau A).linear p).2.2.2.2.2
  have h₆ : Linear F.η fun i => heatBlocks p (Root.leaf (F.P i))
    ((F.S i).scalar ((F.C i).M (F.w i))) := heat_mass A p
  have h₇ := (((tensor_Nb A).linear p).2.2.2.1).add ((tensor_Nb A).linear p).2.2.2.2.1 hη
  have h₈ := ((tensor_H A).linear p).2.2.2.1
  have h₉ := ((tensor_Hnu A).linear p).2.2.2.2.1
  dsimp only [Section.massNorm,Slice.arrays]
  exact (((((((h₁.add h₂ hη).add h₃ hη).add h₄ hη).add h₅ hη).add h₆ hη).add h₇ hη).add h₈
    hη).add h₉ hη

theorem angular_linear (A : F.Normal) :
    Linear F.η fun i => (F.S i).angularNorm (F.C i).arrays (F.P i) (F.e i) := by
  have hη := F.nonneg
  let p : Profiles := (Profiles.exists_order 2 le_rfl).choose
  have h₁ := (F.tensor_cChi.linear p).2.1
  have h₂ : Linear F.η fun i => areaNorm (F.P i) 2 ((F.S i).covector fun x =>
    (F.C i).cZeta (F.w i) x (F.e i)) := (F.two_covector (two_cZeta A)).area
  have h₃ : Linear F.η fun i => areaNorm (F.P i) 2 ((F.S i).covector fun x =>
    (F.C i).dP (F.w i) x fun z => delta (F.C i).b (F.w i) z (F.e i)) :=
      (F.two_covector F.two_dPb).area
  have h₄ := (F.tensor_DW.linear p).2.2.2.1
  dsimp only [Section.angularNorm,Slice.arrays]
  exact ((h₁.add h₂ hη).add h₃ hη).add h₄ hη

end Family
end Curvature.Optical.InitialCap
