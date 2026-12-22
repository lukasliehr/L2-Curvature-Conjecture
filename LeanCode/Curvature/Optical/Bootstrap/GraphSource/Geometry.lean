import Curvature.Optical.Bootstrap.GraphSource.Remainder

/-!
# Smooth fields in the incoming equation

Record the signed remainder with the lapse outside the component
formula, and check the regularity of all three block fields on the
closed strip. The cap derivatives are those of the given smooth
extensions in the prefix.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open CutTrace (first second sigma betaBar)
local notation "D" => Planar.strip s

def b₀ (i : Fin 2) (z : PlaneEvent) :=
  (A.setting.defect z - A.tau z) * betaBar A.setting i z +
    2 * ∑ j, second A.setting A.HBar i j z * first A.setting A.setting.β j z +
    3 * first A.setting A.setting.kappaBar i z * A.setting.ρ z -
    3 * orientation i * first A.setting A.setting.kappaBar (flipIndex i) z * sigma A.setting z +
    first A.setting A.v i z * A.setting.ρ z -
    orientation i * first A.setting A.v (flipIndex i) z * sigma A.setting z

theorem errorEntry_eq (i : Fin 2) (z : PlaneEvent) :
    errorEntry A i z = A.setting.n z * b₀ A i z := by
  simp only [errorEntry,weighted,b₀,smul_eq_mul,Fin.sum_univ_two]
  ring

theorem b₀_smooth (i : Fin 2) : ContDiffOn ℝ ∞ (b₀ A i) D := by
  have hd : ContDiffOn ℝ ∞ A.setting.defect D :=
    fun _ hz => (A.setting.defect_ext hz).regular hz
  have hh := A.assumptions.second_smooth (A.removed_smooth A.incoming_smooth A.tauBar_smooth)
  have hk := A.assumptions.first_smooth A.setting.kappaBar_smooth
  have hv := A.assumptions.first_smooth A.v_smooth
  have ht := (hd.sub A.setting.τ_smooth).mul (betaBar_smooth A i)
  have hp := ContDiffOn.sum (s := Finset.univ) fun j _ => (hh i j).mul (beta_smooth A j)
  have ha := ht.add ((contDiffOn_const (c := (2:ℝ))).mul hp)
  have hb := ha.add (((contDiffOn_const (c := (3:ℝ))).mul (hk i)).mul (rho_smooth A))
  have hc := hb.sub (((contDiffOn_const (c := 3 * orientation i)).mul (hk (flipIndex i))).mul (sigma_smooth A))
  exact (hc.add ((hv i).mul (rho_smooth A))).sub
    (((contDiffOn_const (c := orientation i)).mul (hv (flipIndex i))).mul (sigma_smooth A))

theorem error_smooth : ContDiffOn ℝ ∞ (error A) D := by
  unfold error
  apply ContDiffOn.sum
  intro i _
  exact (slot i).contDiff.comp_contDiffOn
    ((A.setting.n_smooth.mul (b₀_smooth A i)).congr fun z _ => errorEntry_eq A i z)

theorem incoming_smooth : ContDiffOn ℝ ∞ (incoming A) D := by
  unfold incoming
  exact ContDiffOn.sum fun i _ => (slot i).contDiff.comp_contDiffOn (betaBar_smooth A i)

theorem datum_eq (z : PlaneEvent) :
    datum A z = scalarSlot 0 (A.setting.n z * A.setting.ρ z) +
      scalarSlot 1 (A.setting.n z * sigma A.setting z) := by
  apply Massive.W₁_ext <;> simp [datum,scalarSlot,Complex.real_smul]

theorem datum_smooth : ContDiffOn ℝ ∞ (datum A) D :=
  (((scalarSlot 0).contDiff.comp_contDiffOn (A.setting.n_smooth.mul (rho_smooth A))).add
    ((scalarSlot 1).contDiff.comp_contDiffOn
      (A.setting.n_smooth.mul (sigma_smooth A)))).congr fun z _ => datum_eq A z

end Curvature.Optical.Bootstrap.GraphSource
