import Curvature.Initial.SelectedInverse.Rows
import Curvature.Initial.PacketReflection.Basic
import Curvature.FIO.SelectedChart
import Curvature.Initial.SelectedParameters

/-!
# The uncut scalar tests on the actual selected chart
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedInverse
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Data Sign p)
open Optical.NormalData (plus minus)
open CauchyRows (Rows X X₂)
open FIO.Coercivity (Hypotheses AnnularBound velocity spatial)
open FIO.Spectral (Energy)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {τ : ℝ} {D : Data g h u (3/2)}
    {d : FIO.Branch.Data}

open PacketInput (Input Parameters)
open FIO.SelectedChart (Cutoff branch threshold)
open FIO (Scalar)
open Inversion (Amplitude)

def cutoff (χ : FrequencyCutoff) : Cutoff :=
  ⟨χ.ρ,χ.smooth,χ.radial,χ.range,χ.low,χ.high⟩

variable {P : Parameters} {ε K : ℝ} (J : Input P ε) (χ : Cutoff)
    (hs : ε ≤ threshold P χ) (H : PacketReflection.Result J K)

include H

theorem scalar (σ : Sign) (f : Bounds.D) :
    3/4 * ‖f.val‖^2 ≤ ‖(branch J χ hs).regularized σ ⊤ f‖^2 ∧
    ‖(branch J χ hs).regularized σ ⊤ f‖^2 ≤ 5/4 * ‖f.val‖^2 := by
  obtain ⟨T,ht,he⟩ := H.one σ
  have ha := (branch J χ hs).regularized_ae σ ⊤ f
  rw [FIO.SelectedChart.uncut] at ha
  have hh : (branch J χ hs).regularized σ ⊤ f = T f.val :=
    Lp.ext (ha.trans (ht.agrees f).symm)
  rw [hh]
  obtain ⟨hl,hu⟩ := abs_le.mp (he f.val)
  constructor <;> linarith only [hl,hu]

theorem paired {G : Field} (data : Inversion.Data G J.g J.u (3/2))
    (hK : 1 ≤ K) (hτ : K*ε ≤ 1/128)
    (hq : ∀ σ j, AnnularBound (p J.u σ) (spatial J.u σ j) (K*ε))
    (hc : ∀ σ, AnnularBound (p J.u σ) (velocity G J.u σ) (K*ε+1/16)) :
    Hypotheses data (branch J χ hs) (K*ε) :=
  ⟨fun _ => rfl,rfl,FIO.SelectedChart.small J χ hs,scalar J χ hs H,
    mul_nonneg (zero_le_one.trans hK) J.size.1.le,hτ,hq,hc⟩

end Curvature.Initial.SelectedInverse
