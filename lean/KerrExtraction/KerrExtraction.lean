import KerrExtraction.Cap
import KerrExtraction.ExampleBand
import KerrExtraction.LogLaw
import KerrExtraction.MaxwellPower
import KerrExtraction.EndPower
import KerrExtraction.Nonextinction
import KerrExtraction.Dense
import KerrExtraction.ConePower
import KerrExtraction.WeakPole
import KerrExtraction.FieldCorner
import KerrExtraction.AxisResidue
import KerrExtraction.FieldAxis
import KerrExtraction.PolarPower
import KerrExtraction.MovingRemainder
import KerrExtraction.RayFlux
import KerrExtraction.TaylorPole
import KerrExtraction.FluxGrowth
import KerrExtraction.PoleBound
import KerrExtraction.AxisLoad
import KerrExtraction.FinitePole
import KerrExtraction.SmoothCorner
import KerrExtraction.RawPole
import KerrExtraction.PowerOrders
import KerrExtraction.LogOrders
import KerrExtraction.MassLimit
import KerrExtraction.EndLimit

/-!
# Energy extraction in a signed stationary axisymmetric Kerr magnetosphere

Primary entry points:
* `Kerr.extraction_at`
* `Kerr.energy_extraction`
* `Kerr.stress_energy_extraction`
* `Kerr.extraction_from_regular_ends`
* `Kerr.EM.force_free_extraction`
* `Kerr.extremal_log_law`
-/

