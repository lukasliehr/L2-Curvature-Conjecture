import Curvature.Optical.Buffer.Assembly.Choices
import Curvature.Strategy.Framed.Basic

/-!
# The common input of the angular assembly

`st:fm115-2:assembly-input`. The input extends the record of `st:a19-angular-heat:setting` at the
actual cap size ε by the physical threshold, the thresholds of the sharp theorem and the Coulomb
condition of the frame. The physical and angular cap conclusions hold at the size ε, so each of the
three cap rows of every graph costs at most `C_capε`. This gives the sharp prefix at `K_s`, and with
`h ≤ K_oη` the full angular prefix at `K_b = K_o`, `a = ε`. The size ε = 0 is included.
-/

open Set
open scoped ContDiff ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open Initial.StripSelection (Frame)
open InitialCap (AngularTraces Expansion angularThreshold defectCost lapseCost physicalCost
  physicalThreshold physical_witness angular_witness)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A}

/-- **Definition** `st:fm115-2:assembly-input`. -/
structure AssemblyInput (P : AssemblyChoices p) (S h η ε : ℝ) extends
    FaceInput P.toFaceChoices S h η where
  /-- The actual cap size is `η_cap = ε`. -/
  capValue : toFaceInput.capSizeValue = ε
  /-- The size is within the physical threshold `η_opt`, in addition to the angular one. -/
  optical : ε ≤ physicalThreshold P.seed
  /-- The sizes are within the thresholds of the sharp theorem at `K_s`. -/
  sharpRay : h ≤ P.hs
  sharpData : η ≤ P.ηs
  /-- The angle independent frame is a Coulomb frame. -/
  coulomb : broad.slab.Coulomb

namespace AssemblyInput

variable {P : AssemblyChoices p} {S h η ε : ℝ} (D : AssemblyInput P S h η ε)

local notation "U₀" => P.seed.U D.buffer.cap D.buffer.cap_size Frame.standard

include D in
/-- `0 ≤ ε ≤ min(η_*,η_opt)`, `η_* ≤ min(η_cut,ε_g)`, `ε ≤ η ≤ 1`, `0 ≤ h ≤ min(1/1000,h_s)` and
`η ≤ min(η_s,η_ext)`, where `η_ext ≤ η_b`. -/
theorem size_tests : ε ∈ Icc 0 (min (angularThreshold P.seed) (physicalThreshold P.seed)) ∧
    angularThreshold P.seed ≤ min p.η₁ P.seed.threshold ∧ (ε ≤ η ∧ η ∈ Ioc (0:ℝ) 1) ∧
      h ∈ Icc 0 (min (1/1000) P.hs) ∧ η ≤ min P.ηs P.ηE ∧ P.ηE ≤ P.ηb := by
  have h₁ := D.capSize_mem
  have h₂ : D.capSizeValue ≤ angularThreshold P.seed := D.capSize.trans (min_le_left _ _)
  rw [D.capValue] at h₁ h₂
  exact ⟨⟨h₁.1,le_min h₂ D.optical⟩,(angular_witness P.seed).1.2,⟨h₁.2,D.size⟩,
    ⟨D.chart.1,le_min D.chart.2 D.sharpRay⟩,le_min D.sharpData D.buffer.η_le,P.small.2⟩

/-- The initial values are `p₋ = U₀` and `p₊ = V` with `V(x,ω) = -U₀(x,-ω)`. -/
theorem seeds (x : Space) (θ : Sphere) : D.buffer.u (0,x,θ) = U₀ (x,θ) ∧
    D.buffer.plus (0,x,θ) = -U₀ (x,-θ) := by
  refine ⟨D.buffer.seed₀ x θ,?_⟩
  have h := D.buffer.pair 0 D.zero_mem x (-θ)
  rw [neg_neg] at h
  rw [← D.buffer.seed₀ x (-θ),h,neg_neg]

/-- The conclusions of Theorem `st:a16-optical-cap:traces` at the actual size, for the increasing
phase on the product with its positive initial lapse. -/
theorem physical : (∀ (w : Sphere) (x : Space), (D.evolution.input w).regular (0,x)) ∧
    Expansion D.initial.arrays U₀ P.seed.heat (physicalCost P.seed) ε := by
  have he : D.buffer.cap.d.η.toReal = ε := D.capValue
  obtain ⟨h₁,h₂⟩ := (physical_witness P.seed).2.2.2 D.buffer.cap D.buffer.cap_size
    Frame.standard D.evolution (he.trans_le D.optical)
  rw [D.evolution_fields,he] at h₂
  exact ⟨h₁,h₂⟩

/-- The conclusions of Theorem `st:a19-angular-cap:traces` at the actual size, for the seed `U₀` and
for the reflected seed. -/
theorem angular : AngularTraces D.initial (lapseCost P.seed) (defectCost P.seed) ε ∧
    AngularTraces D.initial.reflect (lapseCost P.seed) (defectCost P.seed) ε := by
  have h := D.angular_traces
  rwa [D.capValue] at h

/-- Each cap row of every graph costs at most `C_phε`. -/
theorem rows (σ : NormalData.Sign) (w : Sphere) (z : ℝ) : Bootstrap.CapFields.Rows
    ((D.graph.branch σ w).P₀ z) ((D.graph.branch σ w).cap z) P.seed.heat (physicalCost P.seed) ε :=
  D.toCommonCap.rows D.physical.2 σ w z

/-- The three cap rows cost at most `C_capε` each, and the same bound holds for their sum. -/
theorem capRows : D.CapRows ∧ ∀ σ w z,
    Bootstrap.Root.coordinate ((D.graph.branch σ w).P₀ z) +
        Bootstrap.CapFields.sobolev ((D.graph.branch σ w).P₀ z) ((D.graph.branch σ w).cap z) +
          Bootstrap.CapFields.besov ((D.graph.branch σ w).P₀ z) ((D.graph.branch σ w).cap z)
            P.seed.heat ≤ ENNReal.ofReal (P.Ccap * ε) := by
  have hC := (physical_witness P.seed).1.le
  have hε := D.size_tests.1.1
  refine ⟨fun σ w z => ?_,fun σ w z => ?_⟩
  · rw [D.capValue]
    exact (D.rows σ w z).mono (mul_le_mul_of_nonneg_right (by linarith [P.cap_ge]) hε)
  · exact ((D.rows σ w z).sum (mul_nonneg hC hε)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right P.cap_ge hε))

/-- The graphs form a sharp prefix at `K_s`. No relation between h and η is used. -/
def sharp : Bootstrap.Prefix P.seed.fourier P.seed.heat P.Ks h η S := D.capRows.1.sharp

/-- The sharp estimates hold on the same graphs at every level, with the constant of the choices. -/
theorem sharp_full (σ : NormalData.Sign) (w : Sphere) (z : ℝ) :
    ∃ hl : h + η ≤ Bootstrap.threshold P.Ks, Bootstrap.SharpEstimate.Full
      (Bootstrap.SharpEstimate.select D.sharp D.time.1 D.size.1 σ w z hl) P.sharpCost :=
  P.sharp.positive D.sharp D.sharpRay D.sharpData D.time.1 D.size.1 σ w z

/-- With `h ≤ K_oη` the data are a full input of `st:fb093-1:angular-prefix` at `K_b = K_o` and
`a = ε`, with the same buffer, broad record and graphs. -/
def toPrefix (hh : h ≤ P.Ko*η) : AngularPrefix P.angularChoices S h η :=
  D.toFaceInput.toPrefix hh D.capRows.1

theorem toPrefix_spec (hh : h ≤ P.Ko*η) : (D.toPrefix hh).buffer = D.buffer ∧
    (D.toPrefix hh).broad = D.broad ∧ (D.toPrefix hh).buffer.cap.d.η.toReal = ε ∧
      ∀ σ w, ((D.toPrefix hh).sharp.positive D.time.1).branch σ w =
        (D.graph.branch σ w).enlarge P.bounds.2.1 :=
  ⟨rfl,rfl,D.capValue,fun _ _ => rfl⟩

end AssemblyInput
end Curvature.Optical.Buffer
