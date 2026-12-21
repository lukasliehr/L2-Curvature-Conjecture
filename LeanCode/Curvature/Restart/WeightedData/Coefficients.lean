import Curvature.Restart.WeightedData.Flux
import Curvature.Restart.WeightedData.Budget

/-!
# Uniform coefficients and the cutoff derivative terms

The differentiated coefficient contains two copies of the annular
multiplier. If a derivative hits one, the other stays on H or V,
while the unweighted K is controlled by its given L² estimate.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Transport (Bound Diff)
namespace Energy
variable {Λ M : ℝ}
local notation "Pt" => Sample Λ M
local notation "U" => (fun _ : Pt => (1:ℝ))
local notation "B" => (fun z : Pt => Sample.S z)
local notation "Q" => (fun z : Pt => Sample.S z * Sample.S z)


structure Controlled (f : Sample Λ M → X → ℝ) : Prop where
  smooth : ∀ z, ContDiffOn ℝ ∞ (f z) (exterior z.R)
  value : Bound U (fun z => f z z.x)
  derivative : ∀ p : Idx, Bound U (fun z => RicciCoordinates.part p (f z) z.x)

namespace Controlled
variable {f g : Sample Λ M → X → ℝ}

theorem mul (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun z x => f z x * g z x) :=
  ⟨fun z => (hf.smooth z).mul (hg.smooth z),Bound.left hf.value hg.value,fun p =>
    ((Bound.left (hf.derivative p) hg.value).add (Bound.left hf.value (hg.derivative p))).congr fun z =>
      ((Diff.of_smooth (hf.smooth z) z.inside p).mul
        (Diff.of_smooth (hg.smooth z) z.inside p)).2.symm⟩

theorem inverse (i j : Idx) : Controlled (fun z : Pt => fun x => (z.G x)⁻¹ i j) := by
  refine ⟨fun z => z.slice.smooth_a i j,inv i j,fun p => ?_⟩
  obtain ⟨C,hC,h⟩ := ((Transport.a_rate (Λ := Λ) (M := M) i j).der p).trans
    Transport.first_uniform
  exact ⟨C,hC,fun z => h z.τ⟩

theorem lapse : Controlled (fun z : Pt => z.N₀) := by
  obtain ⟨C,hC,h⟩ := (Transport.n_rate (Λ := Λ) (M := M)).val
  refine ⟨fun z => z.slice.n_smooth,⟨C,hC,fun z => h z.τ⟩,fun p => ?_⟩
  obtain ⟨D,hD,hh⟩ := ((Transport.n_rate (Λ := Λ) (M := M)).der p).trans Transport.total_uniform
  exact ⟨D,hD,fun z => hh z.τ⟩

theorem cutoff (p : Idx) : Bound U (fun z => RicciCoordinates.part p z.m z.x) := by
  refine ⟨|M|,abs_nonneg _,fun z => ?_⟩
  rw [← Real.norm_eq_abs,mul_one]
  exact ((part_le z.m z.x p).trans (z.cut.gradient z.x z.inside)).trans (le_abs_self _)

theorem differentiated (hf : Controlled f) (i p l d : Idx) {w : Pt → ℝ}
    (hw : Bound B (fun z => z.μ * w z)) :
    Bound Q (fun z => RicciCoordinates.part i (fun y => z.m y * z.m y * f z y) z.x *
      K z.K₀ p l d z.x * w z) := by
  have ha := Bound.left (Bound.left (cutoff (Λ := Λ) (M := M) i) hf.value) (raw_K p l d)
  have he := Bound.mul (Bound.add (Bound.add ha ha) (Bound.left (hf.derivative i) (cut_K p l d))) hw
  refine he.congr fun z => ?_
  have hd := Diff.of_smooth z.cut.smooth z.inside i
  rw [((hd.mul hd).mul (Diff.of_smooth (hf.smooth z) z.inside i)).2]
  unfold Sample.μ
  ring

end Controlled

theorem wave_bound : Bound Q (fun z => waveError z.G z.K₀ z.N₀ z.m z.x) := by
  unfold waveError
  refine Bound.sum fun p => Bound.sum fun i => Bound.sum fun j => Bound.sum fun l =>
    Bound.sum fun d => Bound.sum fun r => Bound.sum fun t => ?_
  have hc := (((Controlled.inverse (Λ := Λ) (M := M) i l).mul
    (Controlled.inverse j d)).mul Controlled.lapse).mul (Controlled.inverse r t)
  refine ((hc.differentiated r p i j (w := fun z => H z.G p t l d z.x)
    (cut_H p t l d)).scale 2).congr fun z => ?_
  have he : (fun y => z.m y * z.m y *
      ((z.G y)⁻¹ i l * (z.G y)⁻¹ j d * z.N₀ y * (z.G y)⁻¹ r t)) =
      A z.G z.m z.N₀ i j l d r t := by
    funext y
    simp only [A,coeff,mul_assoc]
  rw [he]
  ring

theorem gauge_bound : Bound Q (fun z => gaugeError z.G z.K₀ z.N₀ z.m z.x) := by
  unfold gaugeError
  refine Bound.sum fun p => Bound.sum fun i => Bound.sum fun j => Bound.sum fun l =>
    Bound.sum fun d => ?_
  have hc := (Controlled.inverse (Λ := Λ) (M := M) i l).mul (Controlled.inverse j d)
  refine ((hc.differentiated i p l d (w := fun z => V z.G z.N₀ p j z.x)
    (cut_V p j)).scale 4).congr fun z => ?_
  have he : (fun y => z.m y * z.m y * ((z.G y)⁻¹ i l * (z.G y)⁻¹ j d)) =
      coeff z.G z.m i j l d := by
    funext y
    simp only [coeff,mul_assoc]
  rw [he]
  ring

theorem momentum_bound : Bound Q (fun z => momentumPair z.G z.K₀ z.N₀ z.m z.x) := by
  unfold momentumPair
  refine Bound.sum fun p => Bound.sum fun j => Bound.sum fun d => ?_
  refine (((inv (Λ := Λ) (M := M) j d).left
    ((cut_D p d).mul (cut_V p j))).scale 4).congr fun z => ?_
  unfold Sample.μ Sample.a
  ring

end Energy
end Curvature.Restart.Exterior
