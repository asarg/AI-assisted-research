# TA system file format, version 1

Recommended filename: `name.ta.json`. Encoding: UTF-8 JSON. A system file defines a finite seeded Tile Automata system; it contains no executable code.

## Required fields

| Field | Meaning |
| --- | --- |
| `format` | Exactly `ta-system/v1` |
| `states` | Nonempty array of objects with distinct string `id` values |
| `initialStates` | Array of state IDs permitted to attach; duplicates forbidden |
| `temperature` | Positive integer attachment threshold |
| `burnout` | Nonnegative integer capacity given to the seed and each attaching tile |
| `seed` | `{ "state": "ID", "x": 0, "y": 0 }`; a single tile |
| `affinities` | Array of `{ "orientation": "h", "first": "A", "second": "B", "strength": 1 }` |
| `transitions` | Array of `{ "orientation": "h", "from": ["A","B"], "to": ["C","B"] }` |

`title` and `metadata` are optional. State objects may include a display `label`, hexadecimal `color` such as `#29a598`, a descriptive `role`, and optional descriptive `glues`. Transition objects may include a distinct `id`.

## Coordinates and order

The coordinate system has east-positive x and north-positive y. Horizontal (`h`) state pairs are ordered **west, east**. Vertical (`v`) pairs are ordered **north, south**. An affinity is directed by the state order; it is not automatically symmetric. An omitted affinity has strength zero. Duplicate entries for the same ordered pair and orientation are invalid; combine them before exporting.

The strengths of different neighboring edges add to determine attachment. Multiple descriptive contributions on a *single* edge in the construction generators combine by maximum; the file stores only that final strength. Strengths are nonnegative integers, with no negative bonds.

## Production rules

1. A tile in `initialStates` may attach at an empty grid point when the sum of its ordered affinities with all existing neighbors is at least `temperature`. Its remaining burnout is initialized to `burnout`.
2. A pair rule may fire when neighboring states match its input and each tile whose state changes has positive remaining burnout.
3. Each changed tile loses exactly one remaining change. An unchanged tile loses none and may participate at zero remaining burnout.
4. No-op pair rules are invalid. Rules sharing an input but having distinct outputs are allowed and express nondeterminism.
5. Tiles neither rotate, move nor detach. No further stability or binding-strength test is imposed on a state transition.
6. Terminality means that no legal attachment **and** no legal transition exists.

No target dimensions, counter values, or preset metadata affect the engine's move legality.

## Complete example

This system grows a cooperative 2 × 2 rectangle and then changes its northeast tile once.

```json
{
  "format": "ta-system/v1",
  "title": "Cooperative 2 × 2 example",
  "temperature": 2,
  "burnout": 1,
  "states": [
    {"id":"S", "label":"Seed", "color":"#e4b15f"},
    {"id":"E", "color":"#4c85df"},
    {"id":"N", "color":"#4c85df"},
    {"id":"F", "color":"#29a598"},
    {"id":"G", "color":"#af79dd"}
  ],
  "initialStates": ["E","N","F"],
  "seed": {"state":"S", "x":0, "y":0},
  "affinities": [
    {"orientation":"h", "first":"S", "second":"E", "strength":2},
    {"orientation":"v", "first":"N", "second":"S", "strength":2},
    {"orientation":"h", "first":"N", "second":"F", "strength":1},
    {"orientation":"v", "first":"F", "second":"E", "strength":1}
  ],
  "transitions": [
    {"id":"finish", "orientation":"v", "from":["F","E"], "to":["G","E"]}
  ],
  "metadata": {"expected":{"width":2,"height":2}}
}
```

## Optional metadata

Generated systems include `family`, `paper`, `parameters`, `description`, `phases`, `nominalBurnout`, and `expected: {width, height}`. Expected dimensions provide a visual guide and a post-run comparison only. Width and height comparisons are translation invariant. A “target match” reports dimensions and filled area; it does not certify the arrangement of terminal states or all possible executions.

## Limits and numeric representation

All numerical model fields must be JavaScript safe integers. This browser edition accepts at most 6,000 states, one million affinities, 200,000 rules, and a 25 MB uploaded file. Seed coordinates lie within ±1 billion. Initial states and references must be declared. The app separately limits executed steps and placed tiles, and labels stopped runs accordingly. Preset arithmetic uses BigInt for counter capacities and integer width decompositions before producing a finite system.

## Assembly export

`ta-run/v1` is an observation file, not a system file to import. It includes the system, original random seed, current generator state, scheduler, a summary, and every tile's coordinate, current state, used changes and remaining burnout. Recorded tile histories are included where available. Fast execution omits earlier histories and the undo record. A fresh run is reproduced by importing its embedded system and choosing the recorded seed and scheduler; manually selected moves or intervening changes of scheduler are not replayed by the seed alone.

The **Back** control restores the preceding assembly and random-generator value. It does not promise that the next randomly selected move will be the same: undo can change the internal ordering of legal moves. Reset and replay from the original seed for exact automatic replay.

## JSON Schema

See `ta-system.schema.json`. The simulator additionally enforces cross-references, semantic conditions and uniqueness that JSON Schema alone does not express.
