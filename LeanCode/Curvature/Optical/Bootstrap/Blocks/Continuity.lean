import Curvature.Optical.Bootstrap.Blocks.Continuity.Calculus
import Curvature.Optical.Bootstrap.Blocks.Continuity.Series
import Curvature.Optical.Massive.Data.Blocks

/-!
# Continuity of heat blocks through both caps

Step 2 of `st:fd112-2:blocks`. The real component path is prescribed
at every time. For each block, multiplication by the square root of
the area density realizes its area norm on the same Lebesgue space.
Finiteness of the literal block sum gives continuity into ℓ¹ of L².
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Family

open Heat (Profiles)
open Heat.Parameter (Time Lists)
open MovingForm (weight weight_ae weight_norm)

variable {s C₀ h η : ℝ} {r : ℕ} (F : Family C₀ h η s) (p : Profiles)
    {u : Time s → Lists r}

theorem block_continuous (hu : Continuous u) (j : ℕ) : Continuous (F.block p u j) :=
  MovingForm.calculus F.joint (p.h j) hu

def weightedBlock (u : Time s → Lists r) (j : ℕ) (t : Time s) : Lists r :=
  weight (F.leaf t) r (F.block p u j t)

theorem weightedBlock_ae (u : Time s → Lists r) (j : ℕ) (t : Time s) :
    ⇑(F.weightedBlock p u j t) =ᵐ[volume] fun x => √((F.slice t).J x) • F.block p u j t x :=
  weight_ae (F.leaf t) _

theorem weightedBlock_norm (u : Time s → Lists r) (j : ℕ) (t : Time s) :
    ‖F.weightedBlock p u j t‖ = ‖F.areaBlock p u j t‖ :=
  (weight_norm (F.leaf t) (F.block p u j t)).trans
    (congrArg norm (((F.leaf t).read r).symm_apply_apply (F.areaBlock p u j t)))

theorem weightedBlock_continuous (hu : Continuous u) (j : ℕ) :
    Continuous (F.weightedBlock p u j) :=
  MovingForm.weight_path F.joint (F.block_continuous p hu j)

theorem areaBlock_norm_continuous (hu : Continuous u) (j : ℕ) :
    Continuous (fun t => ‖F.areaBlock p u j t‖) := by
  simp_rw [← F.weightedBlock_norm]
  exact (F.weightedBlock_continuous p hu j).norm

theorem weightedBlock_bound (u : Time s → Lists r) (j : ℕ) (t : Time s) :
    ‖F.weightedBlock p u j t‖ₑ ≤ ⨆ b, ‖F.areaBlock p u j b‖ₑ := by
  rw [← ofReal_norm,F.weightedBlock_norm,ofReal_norm]
  exact le_iSup (fun b => ‖F.areaBlock p u j b‖ₑ) t

def weightedBlocks (hf : F.Yq p .sup u ≠ ⊤) (t : Time s) : lp (fun _ : ℕ => Lists r) 1 :=
  ⟨fun j => F.weightedBlock p u j t,
    MovingForm.series_mem (show (∑' j, ⨆ b, ‖F.areaBlock p u j b‖ₑ) ≠ ⊤ from hf)
      (F.weightedBlock_bound p u) t⟩

theorem weightedBlocks_ae (hf : F.Yq p .sup u ≠ ⊤) (t : Time s) (j : ℕ) :
    ⇑(F.weightedBlocks p hf t j) =ᵐ[volume] fun x => √((F.slice t).J x) • F.block p u j t x :=
  F.weightedBlock_ae p u j t

theorem weightedBlocks_norm (hf : F.Yq p .sup u ≠ ⊤) (t : Time s) :
    ‖F.weightedBlocks p hf t‖ = ∑' j, ‖F.areaBlock p u j t‖ :=
  (MovingForm.series_norm (F.weightedBlocks p hf t)).trans
    (tsum_congr fun j => F.weightedBlock_norm p u j t)

theorem weightedBlocks_continuous (hu : Continuous u) (hf : F.Yq p .sup u ≠ ⊤) :
    Continuous (F.weightedBlocks p hf) :=
  MovingForm.series_continuous (show (∑' j, ⨆ b, ‖F.areaBlock p u j b‖ₑ) ≠ ⊤ from hf)
    (F.weightedBlock_bound p u) (F.weightedBlock_continuous p hu)

end Curvature.Optical.Massive.Family
