import Curvature.Measure.Coarea.Transported.Columns
import Curvature.Measure.Coarea.Transported.Restriction

/-!
# Transported charts

Definition 30.22 (st:coarea:transported). The Jacobian of a transported
foliation is computed on its two free columns. Restriction fixes both
the time and the label, and gives precisely this Jacobian at every
point, even when some other label has an empty section.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

local notation "S" => 𝓘(ℝ,V)
variable [IsManifold I ∞ M]

local notation "R" => (𝓡∂ 3)
local notation "B" => 𝓘(ℝ,ℝ × Plane)
local notation "F" => 𝓘(ℝ,ℝ × (ℝ × Plane))

namespace TransportedFoliation
open Chart

variable {h} {J' : Set ℝ} {W : Set (ℝ × Plane)} (Φ : TransportedFoliation h J' W)

def columns (z : ℝ × (ℝ × Plane)) (i : Fin 2) : TangentSpace I (Φ.toFun z) :=
  mfderiv F I Φ.toFun z (0,(0,TransportedChart.basis i))

def gamma (z : ℝ × (ℝ × Plane)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => g (Φ.toFun z) (Φ.columns z i) (Φ.columns z j)

def density (z : ℝ × (ℝ × Plane)) : ℝ := Real.sqrt (Φ.gamma z).det

include Φ in
theorem has_restriction (s : ℝ) (hw : (J' ×ˢ sliceDomain W s).Nonempty) :
    Nonempty (TransportedChart h s J' (sliceDomain W s)) := by
  obtain ⟨z,hz⟩ := hw
  obtain ⟨x,_⟩ := Φ.insert_level s hz
  letI : Nonempty (Sheet u s) := ⟨x⟩
  exact ⟨Φ.restrict s⟩

theorem gamma_restrict (s : ℝ) [Nonempty (Sheet u s)] {z : ℝ × Plane}
    (hz : z ∈ J' ×ˢ sliceDomain W s) :
    (Φ.restrict s).gamma z = Φ.gamma (insert s z) := by
  ext i j
  rw [TransportedChart.gamma_apply]
  have hc (i) : (Φ.restrict s).columns z i = Φ.columns (insert s z) i :=
    Φ.restrict_deriv s hz (0,TransportedChart.basis i)
  have he : (Φ.restrict s).map z = Φ.toFun (insert s z) := Φ.restrict_apply s hz
  rw [hc, hc, he]
  rfl

theorem density_restrict (s : ℝ) [Nonempty (Sheet u s)] {z : ℝ × Plane}
    (hz : z ∈ J' ×ˢ sliceDomain W s) :
    (Φ.restrict s).density z = Φ.density (insert s z) := by
  rw [TransportedChart.density, Φ.gamma_restrict s hz]
  rfl

theorem density_pos {z : ℝ × (ℝ × Plane)} (hz : z ∈ Φ.source) :
    0 < Φ.density z := by
  obtain ⟨r,s,y⟩ := z
  have hs : (r,y) ∈ J' ×ˢ sliceDomain W s := by rw [Φ.source_eq] at hz; exact hz
  obtain ⟨x,_⟩ := Φ.insert_level s hs
  letI : Nonempty (Sheet u s) := ⟨x⟩
  exact ((Φ.restrict s).density_pos hs).trans_eq (Φ.density_restrict s hs)

end TransportedFoliation
end Curvature.Coarea
