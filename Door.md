# Single-use passes

## Entry

Allow when all of the following hold:

- The pass is signed.
- Either the holder is on staff or the holder has an escort.

## State transitions

| Current state | Event | Next state | Action |
| --- | --- | --- | --- |
| Valid | Entry authorized | Spent | Open the door |
| Valid | Pass revoked | Revoked | None |

All other events leave the state unchanged and perform no action.

## Guarantees

- A pass opens the door at most once.
- A revoked pass never opens the door.
- An unsigned pass never opens the door.
- A valid signed pass opens the door for staff and escorted visitors.
